#!/usr/bin/env bash
# Print the axioms of every main theorem listed in formalization/manifest.json and fail unless each
# depends exactly on propext, Classical.choice and Quot.sound. One Lean process per theorem keeps the
# memory footprint small. Run after `lake build`. Prints AXIOMS OK on success.
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
expected='[propext, Classical.choice, Quot.sound]'
python3 - > "$tmp/theorems.txt" <<'P'
import json
for a in json.load(open('formalization/manifest.json'))['anchors']:
    if a['kind'] == 'theorem':
        print(a['path'].removesuffix('.lean').replace('/', '.'), a['export'])
P
[ -s "$tmp/theorems.txt" ] || { echo "FAIL: no theorems found in the manifest"; exit 1; }
fail=0
while read -r module name; do
  printf 'import %s\n#print axioms %s\n' "$module" "$name" > "$tmp/probe.lean"
  out=$(lake env lean "$tmp/probe.lean" 2>&1 | tr '\n' ' ' | sed 's/  */ /g')
  axioms=$(sed -n 's/.*depends on axioms: \(\[[^]]*\]\).*/\1/p' <<< "$out")
  if [ "$axioms" = "$expected" ]; then echo "$name: $axioms"; else echo "FAIL $name: $out"; fail=1; fi
done < "$tmp/theorems.txt"
[ $fail = 0 ] && echo "AXIOMS OK"
exit $fail
