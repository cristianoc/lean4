#!/usr/bin/env bash
set -eu
root=$(mktemp -d)
trap 'rm -rf "$root"' EXIT
cd "$root"
cat > lakefile.toml <<'TOML'
name = "cutoff"
[[lean_lib]]
name = "Example"
TOML
mkdir Example
echo 'theorem original : True := trivial' > Example/Base.lean
echo 'import Example.Base' > Example.lean
unset LEAN_RECORD_READS LAKE_READ_CUTOFF
"${LAKE:-lake}" build Example
prefix=.lake/build/lib/lean/Example
cp "$prefix.trace" first.trace
cp "$prefix.olean" first.olean
cp "$prefix.ilean" first.ilean
cp .lake/build/ir/Example.c first.c
cp "$prefix.olean.reads" first.reads
echo 'theorem original : True := id trivial' > Example/Base.lean
"${LAKE:-lake}" build Example > rebuilt.log 2>&1
grep -F 'Built Example.Base (' rebuilt.log
if grep -F 'Built Example (' rebuilt.log; then exit 1; fi
cmp "$prefix.olean" first.olean
cmp "$prefix.ilean" first.ilean
cmp .lake/build/ir/Example.c first.c
cmp "$prefix.olean.reads" first.reads
if cmp -s "$prefix.trace" first.trace; then exit 1; fi
rm "$prefix.olean.reads"
echo 'theorem original : True := id (id trivial)' > Example/Base.lean
"${LAKE:-lake}" build Example > missing.log 2>&1
grep -F 'Built Example (' missing.log

cat > Example/Source.lean <<'LEAN'
/-! Source of a transitive declaration. -/
def transitiveValue (n : Nat) := n + 1
LEAN
echo 'import Example.Source' > Example/Middle.lean
cat > Example/Consumer.lean <<'LEAN'
import Example.Middle
/-! Reduction uses a declaration imported through the middle module. -/
theorem transitiveCopy : transitiveValue 0 = 1 := rfl
LEAN
"${LAKE:-lake}" build +Example.Consumer
sed 's/n + 1/n + 2/' Example/Source.lean > changed.lean
mv changed.lean Example/Source.lean
if "${LAKE:-lake}" build +Example.Consumer > transitive.log 2>&1; then exit 1; fi
grep -F 'error: Example/Consumer.lean:' transitive.log
if grep -F 'Built Example.Middle (' transitive.log; then exit 1; fi

echo 'theorem forkName : True := trivial' > Example/Sibling.lean
cat > Example/Join.lean <<'LEAN'
import Example.Base
import Example.Sibling
/-! First co-importer of two independently valid branches. -/
LEAN
"${LAKE:-lake}" build +Example.Join
echo 'theorem forkName : True := trivial' >> Example/Base.lean
"${LAKE:-lake}" build +Example.Join > compatible.log 2>&1
if grep -F 'Built Example.Join (' compatible.log; then exit 1; fi
echo 'theorem forkName : False → True := fun _ => trivial' > Example/Sibling.lean
if "${LAKE:-lake}" build +Example.Join > conflict.log 2>&1; then exit 1; fi
grep -F "environment already contains 'forkName'" conflict.log

"${LAKE:-lake}" build Example
sed 's/id (id trivial)/id (id (id trivial))/' Example/Base.lean > optout_base.lean
mv optout_base.lean Example/Base.lean
LAKE_READ_CUTOFF=0 "${LAKE:-lake}" build Example > optout.log 2>&1
grep -F 'Built Example (' optout.log
