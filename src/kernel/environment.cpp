/*
Copyright (c) 2013-2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#include <algorithm>
#include <atomic>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <mutex>
#include <utility>
#include <vector>
#include <limits>
#include "runtime/sstream.h"
#include "runtime/thread.h"
#include "runtime/sharecommon.h"
#include "util/io.h"
#include "kernel/environment.h"
#include "kernel/kernel_exception.h"
#include "kernel/type_checker.h"
#include "kernel/quot.h"

namespace lean {
extern "C" object* lean_environment_add(object*, object*);
extern "C" object* lean_environment_find(object*, object*);
extern "C" object* lean_environment_mark_quot_init(object*);
extern "C" uint8 lean_environment_quot_init(object*);
extern "C" object* lean_kernel_record_unfold (object*, object*);
extern "C" object* lean_kernel_get_diag(object*);
extern "C" object* lean_kernel_set_diag(object*, object*);
extern "C" uint8 lean_kernel_diag_is_enabled(object*);

extern "C" size_t lean_read_command();
extern "C" object * lean_runtime_deep_copy(object *);

static const bool g_record_reads = [] {
    auto flag = getenv("LEAN_RECORD_READS");
    return !flag || strcmp(flag, "0") != 0;
}();
static const bool g_module_level_reads = [] {
    auto flag = getenv("LAKE_READ_CUTOFF");
    return !flag || strcmp(flag, "0") != 0;
}();
static std::atomic<bool> g_record_reads_active{false};
static std::atomic<uint64_t> g_read_epoch{1};

using read_set = std::unordered_set<name, name_hash_fn>;
using command_reads = std::map<std::pair<size_t, uint8_t>, read_set>;
static command_reads & reads() { static command_reads r; return r; }
static read_set & read_names() { static read_set pool; return pool; }
static std::mutex g_read_mutex;

constexpr size_t k_max_read_kinds = 32;
constexpr size_t k_max_keyed_exts = 64;
constexpr size_t k_l1_size = 8192;
constexpr size_t k_l1_mask = k_l1_size - 1;
constexpr size_t k_ext_l1_size = 64;
constexpr size_t k_ext_l1_mask = k_ext_l1_size - 1;

static std::vector<std::string> const & keyed_cutoff_exts() {
    static std::vector<std::string> const exts = {
        "Lean.declRangeExt",
        "Lean.docStringExt",
        "Lean.versoDocStringExt",
        "_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt",
        "_private.Lean.DocString.Extension.0.Lean.moduleDocExt",
        "Lean.IR.declMapExt",
        "Lean.Compiler.LCNF.baseExt",
        "Lean.Compiler.LCNF.monoExt",
        "Lean.Compiler.LCNF.impureSigExt",
        "Lean.backwardDefeqAttr",
        "Lean.defeqAttr",
        "Lean.Compiler.implementedByAttr",
        "reducibilityCore",
        "Lean.Elab.WF.eqnInfoExt",
        "Lean.Elab.Structural.eqnInfoExt",
        "Lean.Elab.PartialFixpoint.eqnInfoExt",
        "Lean.auxRecExt",
        "_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt",
        "_private.Lean.Util.CollectAxioms.0.Lean.exportedAxiomsExt",
        "_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt",
        "Lean.Meta.Match.Extension.extension",
        "_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt",
        "_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt",
        "Lean.Compiler.inlineAttrs",
        "Lean.Meta.completionBlackListExt",
        "Lean.Elab.Term.elabAsElim",
        "Lean.Meta.simpExtension",
        "Lean.Meta.instanceExtension",
        "recExt",
        "Lean.Meta.structuralRecArgPosExt",
        "Lean.Compiler.LCNF.specExtension",
        "Lean.Meta.congrKindsExt",
        "Lean.protectedExt",
        "Lean.Compiler.nospecializeAttr",
        "_private.Lean.Compiler.MetaAttr.0.Lean.metaExt",
        "Lean.projectionFnInfoExt",
        "Lean.noConfusionExt",
        "Lean.Compiler.LCNF.monoTypeExt",
        "_private.Lean.Compiler.LCNF.MonoTypes.0.Lean.Compiler.LCNF.trivialStructureInfoExt",
        "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt",
        "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTrivialStructureInfoExt",
        "_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt",
        "_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr",
        "_private.Lean.Namespace.0.Lean.namespacesExt",
        "_private.Lean.Structure.0.Lean.structureExt",
        "Lean.Meta.Grind.grindExt",
        "Lean.Meta.simpExtension.Eq",
        "Lean.Meta.simpExtension.HEq",
        "Lean.Meta.simpExtension.SizeOf",
        "Lean.Meta.simpExtension.BEq",
        "Lean.Meta.simpExtension.Iff",
        "Lean.Meta.simpExtension.Not",
        "Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt",
        "_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt",
        "_private.Lean.ExtraModUses.0.Lean.extraModUses"
    };
    return exts;
}

static uint8_t lookup_keyed_cutoff_ext_id(std::string const & ext) {
    static std::unordered_map<std::string, uint8_t> const map = [] {
        std::unordered_map<std::string, uint8_t> m;
        auto const & exts = keyed_cutoff_exts();
        for (size_t i = 0; i < exts.size(); ++i) {
            m.emplace(exts[i], static_cast<uint8_t>(i));
        }
        return m;
    }();
    auto it = map.find(ext);
    return it == map.end() ? static_cast<uint8_t>(255) : it->second;
}

// Flat open-addressed hash set of `lean::name`, using `Name.hash` (O(1) cached field).
struct flat_name_set {
    struct slot {
        uint64_t hash = 0;
        name val; // anonymous = empty sentinel
    };
    std::vector<slot> slots;
    size_t count = 0;
    bool has_anon = false;

    bool empty() const { return count == 0 && !has_anon; }

    void clear() {
        slots.clear();
        count = 0;
        has_anon = false;
    }

    bool contains(name const & n) const {
        if (n.is_anonymous()) return has_anon;
        if (slots.empty()) return false;
        uint64_t h = n.hash();
        size_t mask = slots.size() - 1;
        size_t idx = static_cast<size_t>(h) & mask;
        while (true) {
            auto const & s = slots[idx];
            if (s.val.is_anonymous()) return false;
            if (s.hash == h && s.val == n) return true;
            idx = (idx + 1) & mask;
        }
    }

    void grow(size_t new_cap) {
        std::vector<slot> next(new_cap);
        size_t mask = new_cap - 1;
        for (auto & s : slots) {
            if (!s.val.is_anonymous()) {
                size_t idx = static_cast<size_t>(s.hash) & mask;
                while (!next[idx].val.is_anonymous()) {
                    idx = (idx + 1) & mask;
                }
                next[idx] = std::move(s);
            }
        }
        slots = std::move(next);
    }

    bool insert(name const & n) {
        if (n.is_anonymous()) {
            if (has_anon) return false;
            has_anon = true;
            return true;
        }
        if (slots.empty()) {
            slots.resize(64);
        } else if ((count + 1) * 2 > slots.size()) {
            grow(slots.size() * 2);
        }
        uint64_t h = n.hash();
        size_t mask = slots.size() - 1;
        size_t idx = static_cast<size_t>(h) & mask;
        while (true) {
            auto & s = slots[idx];
            if (s.val.is_anonymous()) {
                if (lean_is_st(n.raw())) lean_mark_mt(n.raw());
                s.hash = h;
                s.val = n;
                ++count;
                return true;
            }
            if (s.hash == h && s.val == n) return false;
            idx = (idx + 1) & mask;
        }
    }

    template<typename F>
    void for_each(F && f) const {
        if (has_anon) f(name());
        for (auto const & s : slots) {
            if (!s.val.is_anonymous()) f(s.val);
        }
    }
};

struct l1_kind_slot {
    uintptr_t ptr = 0;
    uint32_t mask = 0;
};

struct l1_map_slot {
    uintptr_t ptr = 0;
    uint64_t mask = 0;
};

struct l1_ext_slot {
    uintptr_t ptr = 0;
    uint8_t ext_id = 254; // 254 = empty, 255 = skipped, 0..63 = valid
};

struct flushed_cutoff_reads {
    flat_name_set by_kind[k_max_read_kinds];
    flat_name_set by_ext[k_max_keyed_exts];
    void clear() {
        for (auto & s : by_kind) s.clear();
        for (auto & s : by_ext) s.clear();
    }
};

struct tl_read_cache;
static std::mutex g_tl_registry_mutex;
static std::vector<tl_read_cache *> & tl_registry() {
    static std::vector<tl_read_cache *> r;
    return r;
}
static flushed_cutoff_reads & flushed_cutoff() {
    static flushed_cutoff_reads f;
    return f;
}

struct tl_read_cache {
    uint64_t epoch = 0;
    size_t last_pos = SIZE_MAX;
    bool has_pos = false;
    bool registered = false;
    std::mutex mu;

    // Fast cutoff-mode L1/L2 caches (never acquire global g_read_mutex)
    l1_kind_slot l1_kind[k_l1_size];
    l1_map_slot l1_map[k_l1_size];
    l1_ext_slot l1_ext[k_ext_l1_size];
    flat_name_set l2_kind[k_max_read_kinds];
    flat_name_set l2_map[k_max_keyed_exts];

    // Per-theorem proof-body capture (only active on elabAsync worker threads)
    bool proof_capture_active = false;
    flat_name_set proof_kind[k_max_read_kinds];
    flat_name_set proof_map[k_max_keyed_exts];

    void clear_proof() {
        for (auto & s : proof_kind) { if (!s.empty()) s.clear(); }
        for (auto & s : proof_map) { if (!s.empty()) s.clear(); }
    }

    // Legacy non-cutoff mode (command_reads per-pos JSON)
    read_set by_kind[k_max_read_kinds];
    std::unordered_map<name, read_set, name_hash_fn> map_entries;
    std::unordered_map<name, std::pair<uint8_t, std::string>, name_hash_fn> ext_meta;

    void clear_l1() {
        for (auto & s : l1_kind) { s.ptr = 0; s.mask = 0; }
        for (auto & s : l1_map) { s.ptr = 0; s.mask = 0; }
    }

    void clear_l2() {
        for (auto & s : l2_kind) { if (!s.empty()) s.clear(); }
        for (auto & s : l2_map) { if (!s.empty()) s.clear(); }
    }

    void clear_sets() {
        for (size_t i = 0; i < k_max_read_kinds; ++i) {
            if (!by_kind[i].empty()) by_kind[i].clear();
        }
        if (!map_entries.empty()) map_entries.clear();
    }

    void ensure_registered() {
        if (registered) return;
        std::lock_guard<std::mutex> lock(g_tl_registry_mutex);
        tl_registry().push_back(this);
        registered = true;
    }

    ~tl_read_cache() {
        if (!registered) return;
        std::lock_guard<std::mutex> rlock(g_tl_registry_mutex);
        auto & reg = tl_registry();
        reg.erase(std::remove(reg.begin(), reg.end(), this), reg.end());
        std::lock_guard<std::mutex> lock(mu);
        if (epoch == g_read_epoch.load(std::memory_order_relaxed)) {
            auto & dst = flushed_cutoff();
            for (size_t k = 0; k < k_max_read_kinds; ++k) {
                l2_kind[k].for_each([&](name const & n) { dst.by_kind[k].insert(n); });
            }
            for (size_t e = 0; e < k_max_keyed_exts; ++e) {
                l2_map[e].for_each([&](name const & n) { dst.by_ext[e].insert(n); });
            }
        }
    }
};
static thread_local tl_read_cache g_tl_reads;

static name deep_copy_mt_name(name const & n) {
    object_ref result(lean_runtime_deep_copy(n.raw()));
    name owned(lean_io_result_get_value(result.raw()), true);
    lean_mark_mt(owned.raw());
    return owned;
}

extern "C" LEAN_EXPORT object * lean_enable_read_recording() {
    if (g_record_reads) {
        g_record_reads_active.store(true, std::memory_order_release);
    }
    return box(0);
}

extern "C" LEAN_EXPORT object * lean_disable_read_recording() {
    g_record_reads_active.store(false, std::memory_order_release);
    return box(0);
}

static inline bool is_persistent_obj(object * o) {
    return lean_is_scalar(o) || lean_is_persistent(o);
}

void record_command_read(uint8_t kind, name const & n) {
    if (!g_record_reads_active.load(std::memory_order_relaxed)) return;
    size_t pos = lean_read_command();
    // Initializers, axiom collection and persistent lint serialization can run outside commands.
    if (pos == SIZE_MAX && kind != 15 && kind != 16 && kind != 19 && kind != 20 && kind != 21 && kind != 26) return;

    if (g_module_level_reads) {
        if (kind == 14 || kind >= k_max_read_kinds) return;
        uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
        if (g_tl_reads.epoch != ep) {
            g_tl_reads.ensure_registered();
            std::lock_guard<std::mutex> lock(g_tl_reads.mu);
            g_tl_reads.clear_l1();
            g_tl_reads.clear_l2();
            g_tl_reads.epoch = ep;
        }
        object * raw = n.raw();
        bool pers = is_persistent_obj(raw);
        uint32_t bit = static_cast<uint32_t>(1u) << kind;
        uintptr_t pval = reinterpret_cast<uintptr_t>(raw);
        size_t l1_idx = (pval >> 4) & k_l1_mask;
        if (pers) {
            auto & slot = g_tl_reads.l1_kind[l1_idx];
            if (slot.ptr == pval && (slot.mask & bit)) {
                return;
            }
        }
        {
            std::lock_guard<std::mutex> lock(g_tl_reads.mu);
            g_tl_reads.l2_kind[kind].insert(n);
        }
        if (g_tl_reads.proof_capture_active) {
            g_tl_reads.proof_kind[kind].insert(n);
        }
        if (pers) {
            auto & slot = g_tl_reads.l1_kind[l1_idx];
            if (slot.ptr == pval) {
                slot.mask |= bit;
            } else {
                slot.ptr = pval;
                slot.mask = bit;
            }
        }
        return;
    }

    if (kind < k_max_read_kinds) {
        uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
        if (g_tl_reads.epoch != ep || !g_tl_reads.has_pos || g_tl_reads.last_pos != pos) {
            g_tl_reads.clear_sets();
            g_tl_reads.epoch = ep;
            g_tl_reads.last_pos = pos;
            g_tl_reads.has_pos = true;
        }
        if (g_tl_reads.by_kind[kind].find(n) != g_tl_reads.by_kind[kind].end()) {
            return;
        }
    }

    name owned_ref;
    {
        std::lock_guard<std::mutex> lock(g_read_mutex);
        auto & names = reads()[{pos, kind}];
        auto existing = names.find(n);
        if (existing == names.end()) {
            // A caller may release the compacted region containing the original name.
            auto & pool = read_names();
            auto it = pool.find(n);
            if (it == pool.end()) {
                it = pool.insert(deep_copy_mt_name(n)).first;
            }
            names.insert(*it);
            owned_ref = *it;
        } else {
            owned_ref = *existing;
        }
    }
    if (kind < k_max_read_kinds) {
        g_tl_reads.by_kind[kind].insert(std::move(owned_ref));
    }
}

static uint8_t resolve_ext_id_fast(object * ext_obj) {
    bool pers = is_persistent_obj(ext_obj);
    uintptr_t pval = reinterpret_cast<uintptr_t>(ext_obj);
    size_t idx = (pval >> 4) & k_ext_l1_mask;
    if (pers) {
        auto & slot = g_tl_reads.l1_ext[idx];
        if (slot.ptr == pval && slot.ext_id != 254) {
            return slot.ext_id;
        }
    }
    name ext_name(ext_obj, true);
    auto meta_it = g_tl_reads.ext_meta.find(ext_name);
    uint8_t eid;
    if (meta_it == g_tl_reads.ext_meta.end()) {
        std::string s = (sstream() << ext_name).str();
        eid = lookup_keyed_cutoff_ext_id(s);
        g_tl_reads.ext_meta.emplace(deep_copy_mt_name(ext_name), std::make_pair(eid, std::move(s)));
    } else {
        eid = meta_it->second.first;
    }
    if (pers) {
        g_tl_reads.l1_ext[idx] = { pval, eid };
    }
    return eid;
}

extern "C" LEAN_EXPORT object * lean_record_map_entry(object * ext_obj, object * key_obj, object * x) {
    if (!g_record_reads_active.load(std::memory_order_relaxed)) return x;
    size_t pos = lean_read_command();
    if (pos == SIZE_MAX) return x;

    if (g_module_level_reads) {
        uint8_t eid = resolve_ext_id_fast(ext_obj);
        if (eid >= k_max_keyed_exts) return x;
        uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
        if (g_tl_reads.epoch != ep) {
            g_tl_reads.ensure_registered();
            std::lock_guard<std::mutex> lock(g_tl_reads.mu);
            g_tl_reads.clear_l1();
            g_tl_reads.clear_l2();
            g_tl_reads.epoch = ep;
        }
        bool pers = is_persistent_obj(key_obj);
        uint64_t bit = static_cast<uint64_t>(1) << eid;
        uintptr_t pval = reinterpret_cast<uintptr_t>(key_obj);
        size_t l1_idx = (pval >> 4) & k_l1_mask;
        if (pers) {
            auto & slot = g_tl_reads.l1_map[l1_idx];
            if (slot.ptr == pval && (slot.mask & bit)) {
                return x;
            }
        }
        {
            name key(key_obj, true);
            std::lock_guard<std::mutex> lock(g_tl_reads.mu);
            g_tl_reads.l2_map[eid].insert(key);
            if (g_tl_reads.proof_capture_active) {
                g_tl_reads.proof_map[eid].insert(key);
            }
        }
        if (pers) {
            auto & slot = g_tl_reads.l1_map[l1_idx];
            if (slot.ptr == pval) {
                slot.mask |= bit;
            } else {
                slot.ptr = pval;
                slot.mask = bit;
            }
        }
        return x;
    }

    uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
    if (g_tl_reads.epoch != ep || !g_tl_reads.has_pos || g_tl_reads.last_pos != pos) {
        g_tl_reads.clear_sets();
        g_tl_reads.epoch = ep;
        g_tl_reads.last_pos = pos;
        g_tl_reads.has_pos = true;
    }

    name ext_name(ext_obj, true);
    auto meta_it = g_tl_reads.ext_meta.find(ext_name);
    if (meta_it == g_tl_reads.ext_meta.end()) {
        std::string s = (sstream() << ext_name).str();
        uint8_t eid = lookup_keyed_cutoff_ext_id(s);
        meta_it = g_tl_reads.ext_meta.emplace(deep_copy_mt_name(ext_name), std::make_pair(eid, std::move(s))).first;
    }

    name key(key_obj, true);
    auto & seen = g_tl_reads.map_entries[meta_it->first];
    if (seen.find(key) != seen.end()) return x;

    name owned_key = deep_copy_mt_name(key);
    seen.insert(owned_key);
    name combined(owned_key, meta_it->second.second.c_str());
    lean_mark_mt(combined.raw());
    {
        std::lock_guard<std::mutex> lock(g_read_mutex);
        auto & names = reads()[{pos, 13}];
        if (names.find(combined) == names.end()) {
            auto & pool = read_names();
            auto it = pool.find(combined);
            if (it == pool.end()) {
                it = pool.insert(combined).first;
            }
            names.insert(*it);
        }
    }
    return x;
}

extern "C" LEAN_EXPORT object * lean_record_read(uint8_t kind, object * n, object * x) {
    record_command_read(kind, name(n, true));
    return x;
}

extern "C" LEAN_EXPORT object * lean_proof_reads_begin() {
    if (!g_record_reads_active.load(std::memory_order_relaxed) || !g_module_level_reads) {
        g_tl_reads.proof_capture_active = false;
        return box(0);
    }
    uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
    if (g_tl_reads.epoch != ep) {
        g_tl_reads.ensure_registered();
        std::lock_guard<std::mutex> lock(g_tl_reads.mu);
        g_tl_reads.clear_l1();
        g_tl_reads.clear_l2();
        g_tl_reads.epoch = ep;
    } else {
        g_tl_reads.clear_l1();
    }
    g_tl_reads.clear_proof();
    g_tl_reads.proof_capture_active = true;
    return box(0);
}

extern "C" LEAN_EXPORT object * lean_proof_reads_end() {
    if (!g_tl_reads.proof_capture_active) {
        return lean_mk_empty_array();
    }
    g_tl_reads.proof_capture_active = false;

    flat_name_set body_set;
    for (size_t k : {3u, 6u, 20u}) {
        g_tl_reads.proof_kind[k].for_each([&](name const & n) { body_set.insert(n); });
    }
    flat_name_set info_set;
    for (size_t k : {2u, 5u}) {
        g_tl_reads.proof_kind[k].for_each([&](name const & n) {
            if (!body_set.contains(n)) info_set.insert(n);
        });
    }
    flat_name_set sig_set;
    for (size_t k : {0u, 1u, 7u, 26u}) {
        g_tl_reads.proof_kind[k].for_each([&](name const & n) {
            if (!body_set.contains(n) && !info_set.contains(n)) sig_set.insert(n);
        });
    }

    object * rows = lean_mk_empty_array();
    auto emit_set = [&](uint8_t kind, uint8_t ext_id, flat_name_set const & set) {
        if (set.empty()) return;
        set.for_each([&](name const & n) {
            object * inner = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(inner, 0, box(ext_id));
            lean_ctor_set(inner, 1, n.to_obj_arg());
            object * row = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(row, 0, box(kind));
            lean_ctor_set(row, 1, inner);
            rows = lean_array_push(rows, row);
        });
    };

    emit_set(0, 255, sig_set);
    emit_set(2, 255, info_set);
    emit_set(3, 255, body_set);
    for (uint8_t k = 0; k < k_max_read_kinds; ++k) {
        if (k == 0 || k == 1 || k == 2 || k == 3 || k == 5 || k == 6 || k == 7 || k == 13 || k == 14 || k == 20 || k == 26)
            continue;
        emit_set(k, 255, g_tl_reads.proof_kind[k]);
    }
    auto const & exts = keyed_cutoff_exts();
    for (size_t e = 0; e < exts.size(); ++e) {
        emit_set(13, static_cast<uint8_t>(e), g_tl_reads.proof_map[e]);
    }
    g_tl_reads.clear_proof();
    return rows;
}

extern "C" LEAN_EXPORT object * lean_replay_proof_reads(b_obj_arg rows) {
    if (!g_record_reads_active.load(std::memory_order_relaxed) || !g_module_level_reads) {
        return box(0);
    }
    uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
    if (g_tl_reads.epoch != ep) {
        g_tl_reads.ensure_registered();
        std::lock_guard<std::mutex> lock(g_tl_reads.mu);
        g_tl_reads.clear_l1();
        g_tl_reads.clear_l2();
        g_tl_reads.epoch = ep;
    }
    size_t sz = lean_array_size(rows);
    std::lock_guard<std::mutex> lock(g_tl_reads.mu);
    for (size_t i = 0; i < sz; ++i) {
        object * row = lean_array_get_core(rows, i);
        uint8_t kind = static_cast<uint8_t>(lean_unbox(lean_ctor_get(row, 0)));
        object * inner = lean_ctor_get(row, 1);
        uint8_t eid = static_cast<uint8_t>(lean_unbox(lean_ctor_get(inner, 0)));
        name n(lean_ctor_get(inner, 1), true);
        if (kind == 13) {
            if (eid < k_max_keyed_exts) g_tl_reads.l2_map[eid].insert(n);
        } else if (kind < k_max_read_kinds) {
            g_tl_reads.l2_kind[kind].insert(n);
        }
    }
    return box(0);
}

extern "C" LEAN_EXPORT object * lean_keyed_cutoff_ext_names(obj_arg) {
    auto const & exts = keyed_cutoff_exts();
    object * ext_arr = lean_mk_empty_array();
    for (auto const & s : exts) {
        ext_arr = lean_array_push(ext_arr, mk_string(s));
    }
    return ext_arr;
}

/* Collect deduplicated, hierarchy-collapsed cutoff reads: `Array String × Array (UInt8 × UInt8 × Name)` */
extern "C" LEAN_EXPORT object * lean_collect_reads_cutoff() {
    flushed_cutoff_reads merged;
    {
        std::lock_guard<std::mutex> rlock(g_tl_registry_mutex);
        uint64_t ep = g_read_epoch.load(std::memory_order_relaxed);
        auto & fl = flushed_cutoff();
        for (size_t k = 0; k < k_max_read_kinds; ++k) {
            fl.by_kind[k].for_each([&](name const & n) { merged.by_kind[k].insert(n); });
        }
        for (size_t e = 0; e < k_max_keyed_exts; ++e) {
            fl.by_ext[e].for_each([&](name const & n) { merged.by_ext[e].insert(n); });
        }
        fl.clear();
        for (tl_read_cache * tl : tl_registry()) {
            std::lock_guard<std::mutex> lock(tl->mu);
            if (tl->epoch == ep) {
                for (size_t k = 0; k < k_max_read_kinds; ++k) {
                    tl->l2_kind[k].for_each([&](name const & n) { merged.by_kind[k].insert(n); });
                }
                for (size_t e = 0; e < k_max_keyed_exts; ++e) {
                    tl->l2_map[e].for_each([&](name const & n) { merged.by_ext[e].insert(n); });
                }
                tl->clear_l2();
            }
        }
        g_read_epoch.fetch_add(1, std::memory_order_release);
    }

    // Collapse constant-read strength hierarchy: body (3,6,20) > info (2,5) > sig (0,1,7,26).
    flat_name_set body_set;
    for (size_t k : {3u, 6u, 20u}) {
        merged.by_kind[k].for_each([&](name const & n) { body_set.insert(n); });
    }
    flat_name_set info_set;
    for (size_t k : {2u, 5u}) {
        merged.by_kind[k].for_each([&](name const & n) {
            if (!body_set.contains(n)) info_set.insert(n);
        });
    }
    flat_name_set sig_set;
    for (size_t k : {0u, 1u, 7u, 26u}) {
        merged.by_kind[k].for_each([&](name const & n) {
            if (!body_set.contains(n) && !info_set.contains(n)) sig_set.insert(n);
        });
    }

    object * rows = lean_mk_empty_array();
    auto emit_set = [&](uint8_t kind, uint8_t ext_id, flat_name_set const & set) {
        if (set.empty()) return;
        std::vector<name> sorted;
        sorted.reserve(set.count + (set.has_anon ? 1 : 0));
        set.for_each([&](name const & n) { sorted.push_back(n); });
        std::sort(sorted.begin(), sorted.end());
        for (auto const & n : sorted) {
            object * inner = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(inner, 0, box(ext_id));
            lean_ctor_set(inner, 1, n.to_obj_arg());
            object * row = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(row, 0, box(kind));
            lean_ctor_set(row, 1, inner);
            rows = lean_array_push(rows, row);
        }
    };

    emit_set(0, 255, sig_set);
    emit_set(2, 255, info_set);
    emit_set(3, 255, body_set);
    for (uint8_t k = 0; k < k_max_read_kinds; ++k) {
        if (k == 0 || k == 1 || k == 2 || k == 3 || k == 5 || k == 6 || k == 7 || k == 13 || k == 14 || k == 20 || k == 26)
            continue;
        emit_set(k, 255, merged.by_kind[k]);
    }
    auto const & exts = keyed_cutoff_exts();
    for (size_t e = 0; e < exts.size(); ++e) {
        emit_set(13, static_cast<uint8_t>(e), merged.by_ext[e]);
    }

    object * ext_arr = lean_mk_empty_array();
    for (auto const & s : exts) {
        ext_arr = lean_array_push(ext_arr, mk_string(s));
    }
    object * pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, ext_arr);
    lean_ctor_set(pair, 1, rows);
    return pair;
}

extern "C" LEAN_EXPORT object * lean_collect_reads() {
    std::lock_guard<std::mutex> lock(g_read_mutex);
    object * rows = lean_mk_empty_array();
    for (auto const & group : reads()) {
        std::vector<name> sorted(group.second.begin(), group.second.end());
        std::sort(sorted.begin(), sorted.end());
        for (auto const & n : sorted) {
            object * event = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(event, 0, box(group.first.second));
            lean_ctor_set(event, 1, n.to_obj_arg());
            object * row = lean_alloc_ctor(0, 2, 0);
            lean_ctor_set(row, 0, lean_usize_to_nat(group.first.first));
            lean_ctor_set(row, 1, event);
            rows = lean_array_push(rows, row);
        }
    }
    reads().clear();
    read_names().clear();
    g_read_epoch.fetch_add(1, std::memory_order_relaxed);
    return rows;
}

void diagnostics::record_unfold(name const & decl_name) {
    m_obj = lean_kernel_record_unfold(m_obj, decl_name.to_obj_arg());
}

scoped_diagnostics::scoped_diagnostics(environment const & env, bool collect) {
    if (collect) {
        diagnostics d(env.get_diag());
        if (lean_kernel_diag_is_enabled(d.to_obj_arg())) {
            m_diag = new diagnostics(d);
        } else
            m_diag = nullptr;
    } else {
        m_diag = nullptr;
    }
}

scoped_diagnostics::~scoped_diagnostics() {
    if (m_diag)
        delete m_diag;
}

environment scoped_diagnostics::update(environment const & env) const {
    if (m_diag)
        return env.set_diag(*m_diag);
    else
        return env;
}

diagnostics environment::get_diag() const {
    return diagnostics(lean_kernel_get_diag(to_obj_arg()));
}

environment environment::set_diag(diagnostics const & diag) const {
    return environment(lean_kernel_set_diag(to_obj_arg(), diag.to_obj_arg()));
}

bool environment::is_quot_initialized() const {
    return lean_environment_quot_init(to_obj_arg()) != 0;
}

void environment::mark_quot_initialized() {
    m_obj = lean_environment_mark_quot_init(m_obj);
}

optional<constant_info> environment::find(name const & n) const {
    record_command_read(5, n);
    return to_optional<constant_info>(lean_environment_find(to_obj_arg(), n.to_obj_arg()));
}

constant_info environment::get(name const & n) const {
    record_command_read(5, n);
    object * o = lean_environment_find(to_obj_arg(), n.to_obj_arg());
    if (is_scalar(o))
        throw unknown_constant_exception(*this, n);
    constant_info r(cnstr_get(o, 0), true);
    dec(o);
    return r;
}

static void check_no_metavar(environment const & env, name const & n, expr const & e) {
    if (has_metavar(e))
        throw declaration_has_metavars_exception(env, n, e);
}

static void check_no_fvar(environment const & env, name const & n, expr const & e) {
    if (has_fvar(e))
        throw declaration_has_free_vars_exception(env, n, e);
}

void check_no_metavar_no_fvar(environment const & env, name const & n, expr const & e) {
    check_no_metavar(env, n, e);
    check_no_fvar(env, n, e);
}

void check_no_loose_bvars (environment const & env, expr const & e) {
    if (has_loose_bvars(e))
        throw kernel_exception(env, "type checker does not support loose bound variables, replace them with free variables before invoking it");
}

static void check_name(environment const & env, name const & n) {
    if (env.find(n))
        throw already_declared_exception(env, n);
}

void environment::check_name(name const & n) const {
    ::lean::check_name(*this, n);
}

static void check_duplicated_univ_params(environment const & env, names ls) {
    while (!is_nil(ls)) {
        auto const & p = head(ls);
        ls = tail(ls);
        if (std::find(ls.begin(), ls.end(), p) != ls.end()) {
            throw kernel_exception(env, sstream() << "failed to add declaration to environment, "
                                   << "duplicate universe level parameter: '"
                                   << p << "'");
        }
    }
}

void environment::check_duplicated_univ_params(names ls) const {
    ::lean::check_duplicated_univ_params(*this, ls);
}

static void check_constant_val(environment const & env, constant_val const & v, type_checker & checker) {
    check_name(env, v.get_name());
    check_duplicated_univ_params(env, v.get_lparams());
    check_no_metavar_no_fvar(env, v.get_name(), v.get_type());
    expr sort = checker.check(v.get_type(), v.get_lparams());
    checker.ensure_sort(sort, v.get_type());
}

static void check_constant_val(environment const & env, constant_val const & v, diagnostics * diag, definition_safety ds) {
    type_checker checker(env, diag, ds);
    check_constant_val(env, v, checker);
}

static void check_constant_val(environment const & env, constant_val const & v, diagnostics * diag, bool safe_only) {
    check_constant_val(env, v, diag, safe_only ? definition_safety::safe : definition_safety::unsafe);
}

void environment::add_core(constant_info const & info) {
    record_command_read(7, info.get_name());
    m_obj = lean_environment_add(m_obj, info.to_obj_arg());
}

environment environment::add(constant_info const & info) const {
    record_command_read(7, info.get_name());
    return environment(lean_environment_add(to_obj_arg(), info.to_obj_arg()));
}

environment environment::add_axiom(declaration const & d, bool check) const {
    scoped_diagnostics diag(*this, check);
    axiom_val const & v = d.to_axiom_val();
    if (check)
        check_constant_val(*this, v.to_constant_val(), diag.get(), !d.is_unsafe());
    return diag.update(add(constant_info(d)));
}

environment environment::add_definition(declaration const & d, bool check) const {
    scoped_diagnostics diag(*this, check);
    definition_val const & v = d.to_definition_val();
    if (v.is_unsafe()) {
        /* Meta definition can be recursive.
           So, we check the header, add, and then type check the body. */
        if (check) {
            type_checker checker(*this, diag.get(), definition_safety::unsafe);
            check_constant_val(*this, v.to_constant_val(), checker);
        }
        environment new_env = add(constant_info(d));
        if (check) {
            type_checker checker(new_env, diag.get(), definition_safety::unsafe);
            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());
            expr val_type = checker.check(v.get_value(), v.get_lparams());
            if (!checker.is_def_eq(val_type, v.get_type()))
                throw definition_type_mismatch_exception(new_env, d, val_type);
        }
        return diag.update(new_env);
    } else {
        if (check) {
            type_checker checker(*this, diag.get());
            check_constant_val(*this, v.to_constant_val(), checker);
            check_no_metavar_no_fvar(*this, v.get_name(), v.get_value());
            expr val_type = checker.check(v.get_value(), v.get_lparams());
            if (!checker.is_def_eq(val_type, v.get_type()))
                throw definition_type_mismatch_exception(*this, d, val_type);
        }
        return diag.update(add(constant_info(d)));
    }
}

environment environment::add_theorem(declaration const & d, bool check) const {
    scoped_diagnostics diag(*this, check);
    theorem_val const & v = d.to_theorem_val();
    if (check) {
        type_checker checker(*this, diag.get());
        sharecommon_persistent_fn share;
        expr val(share(v.get_value().raw()));
        expr type(share(v.get_type().raw()));
        check_constant_val(*this, v.to_constant_val(), checker);
        if (!checker.is_prop(type))
            throw theorem_type_is_not_prop(*this, v.get_name(), type);
        check_no_metavar_no_fvar(*this, v.get_name(), val);
        expr val_type = checker.check(val, v.get_lparams());
        if (!checker.is_def_eq(val_type, type))
            throw definition_type_mismatch_exception(*this, d, val_type);
    }
    return diag.update(add(constant_info(d)));
}

environment environment::add_opaque(declaration const & d, bool check) const {
    scoped_diagnostics diag(*this, check);
    opaque_val const & v = d.to_opaque_val();
    if (check) {
        type_checker checker(*this, diag.get());
        check_constant_val(*this, v.to_constant_val(), checker);
        check_no_metavar_no_fvar(*this, v.get_name(), v.get_value());
        expr val_type = checker.check(v.get_value(), v.get_lparams());
        if (!checker.is_def_eq(val_type, v.get_type()))
            throw definition_type_mismatch_exception(*this, d, val_type);
    }
    return diag.update(add(constant_info(d)));
}

environment environment::add_mutual(declaration const & d, bool check) const {
    scoped_diagnostics diag(*this, check);
    definition_vals const & vs = d.to_definition_vals();
    if (empty(vs))
        throw kernel_exception(*this, "invalid empty mutual definition");
    definition_safety safety = head(vs).get_safety();
    if (safety == definition_safety::safe)
        throw kernel_exception(*this, "invalid mutual definition, declaration is not tagged as unsafe/partial");
    names const & lparams = head(vs).get_lparams();
    /* Check declarations header */
    if (check) {
        type_checker checker(*this, diag.get(), safety);
        name_set found;
        for (definition_val const & v : vs) {
            if (v.get_safety() != safety)
                throw kernel_exception(*this, "invalid mutual definition, declarations must have the same safety annotation");
            if (v.get_lparams() != lparams)
                throw kernel_exception(*this, "invalid mutual definition, declarations must have the same universe level parameters");
            /* The `check_name` in `check_constant_val` only sees `*this`, where none of the block's
               own names have been declared yet, so duplicates within the block need their own check.
               Otherwise every member but the last would be added and then overwritten. */
            if (found.contains(v.get_name()))
                throw kernel_exception(*this, sstream() << "invalid mutual definition, duplicate declaration name '"
                                       << v.get_name() << "'");
            found.insert(v.get_name());
            check_constant_val(*this, v.to_constant_val(), checker);
        }
    }
    /* Add declarations */
    environment new_env = *this;
    for (definition_val const & v : vs) {
        new_env.add_core(constant_info(v));
    }
    /* Check actual definitions */
    if (check) {
        type_checker checker(new_env, diag.get(), safety);
        for (definition_val const & v : vs) {
            check_no_metavar_no_fvar(new_env, v.get_name(), v.get_value());
            expr val_type = checker.check(v.get_value(), v.get_lparams());
            if (!checker.is_def_eq(val_type, v.get_type()))
                throw definition_type_mismatch_exception(new_env, d, val_type);
        }
    }
    return diag.update(new_env);
}

environment environment::add(declaration const & d, bool check) const {
    switch (d.kind()) {
    case declaration_kind::Axiom:            return add_axiom(d, check);
    case declaration_kind::Definition:       return add_definition(d, check);
    case declaration_kind::Theorem:          return add_theorem(d, check);
    case declaration_kind::Opaque:           return add_opaque(d, check);
    case declaration_kind::MutualDefinition: return add_mutual(d, check);
    case declaration_kind::Quot:             return add_quot();
    case declaration_kind::Inductive:        return add_inductive(d);
    }
    lean_unreachable();
}
/*
addDeclCore (env : Environment) (maxHeartbeats : USize) (maxRecDepth : USize) (decl : @& Declaration)
  (cancelTk? : @& Option IO.CancelToken) : Except Kernel.Exception Environment
*/
extern "C" LEAN_EXPORT object * lean_add_decl(object * env, size_t max_heartbeat, size_t max_rec_depth,
    object * decl, object * opt_cancel_tk) {
    scope_max_heartbeat s(max_heartbeat);
    scope_max_rec_depth s2(max_rec_depth);
    scope_cancel_tk s3(is_scalar(opt_cancel_tk) ? nullptr : cnstr_get(opt_cancel_tk, 0));
    return catch_kernel_exceptions<environment>([&]() {
            return environment(env).add(declaration(decl, true));
        });
}

extern "C" LEAN_EXPORT object * lean_add_decl_without_checking(object * env, object * decl) {
    return catch_kernel_exceptions<environment>([&]() {
            return environment(env).add(declaration(decl, true), false);
        });
}

void initialize_environment() {
}

void finalize_environment() {
}
}
