set -eu
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
LEAN_RECORD_READS=0 lean Reads.lean -o "$dir/off.olean"
test ! -e "$dir/off.olean.reads"
LEAN_RECORD_READS=1 lean Reads.lean -o "$dir/on.olean"
cmp "$dir/off.olean" "$dir/on.olean"
python3 - "$dir/on.olean.reads" <<'PY'
import json
import sys

groups = {}
with open(sys.argv[1]) as stream:
    for line in stream:
        pos, kind, *names = json.loads(line)
        groups.setdefault(pos, set()).add((kind, *names))

def command(name):
    (events,) = [events for events in groups.values() if (7, name) in events]
    return events

assert (6, "readTarget") in command("kernelUser")
assert (5, "kernelUser") in command("proofUser")
assert (6, "kernelUser") not in command("proofUser")
assert command("readTarget") is not command("kernelUser")
colors = command("ReadColor")
assert {(7, "ReadColor.red"), (7, "ReadColor.blue"), (7, "ReadColor.rec")} <= colors
assert (13, "Nat", "Lean.declRangeExt") in command("importedLine")
assert (13, "missingRangeTarget", "Lean.declRangeExt") in command("missingRange")
assert (4, "Lean.declRangeExt") not in command("proofUser")
assert any((13, "ScopeProbe", "Lean.Meta.simpExtension") in events for events in groups.values())
assert any(kind == 21 for events in groups.values() for kind, *_ in events)
assert (24, "missingProbeSuffix") in command("suffixProbe")
PY

# Code emission runs after the frontend and can consult imported compiler attributes.
LEAN_RECORD_READS=1 lean Reads.lean -o "$dir/code.olean" -i "$dir/code.ilean" -c "$dir/code.c"
python3 - "$dir/code.olean.reads" <<'PY'
import json
import sys

with open(sys.argv[1]) as stream:
    rows = list(map(json.loads, stream))
assert any(pos == len(open("Reads.lean", "rb").read()) + 1 and kind in (4, 13, 18) for pos, kind, *_ in rows)
PY
