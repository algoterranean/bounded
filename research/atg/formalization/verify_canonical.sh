#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$here"
lean -o "$build/TwoSortedSemantics.olean" TwoSortedSemantics.lean
cd "$root/.local/mathlib/mathlib4"
lake env lean --root="$here" -o "$build/NonstandardArithmetic.olean" "$here/NonstandardArithmetic.lean"
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root="$here" -o "$build/NonstandardStrings.olean" "$here/NonstandardStrings.lean"
if [[ ${1:-} = --audit ]]; then
  python - "$here" "$build" <<'PY'
import pathlib,re,sys
src,out=map(pathlib.Path,sys.argv[1:])
s=(src/'CanonicalStrings.lean').read_text()
names=[]
ns='ATG.CanonicalStrings'
for l in s.splitlines():
    if l=='namespace Basic': ns='ATG.CanonicalStrings.Basic'
    elif l=='end Basic': ns='ATG.CanonicalStrings'
    m=re.match(r'^theorem (\w+)',l)
    if m: names.append(f'{ns}.{m[1]}')
print('Full axiom audit of',len(names),'theorems')
(out/'CanonicalStrings.lean').write_text(s+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
PY
  lake env lean --root="$build" -o "$build/CanonicalStrings.olean" "$build/CanonicalStrings.lean"
else
  lake env lean --root="$here" -o "$build/CanonicalStrings.olean" "$here/CanonicalStrings.lean"
fi
lake env lean "$here/BoundedCanonicalTransfer.lean"
