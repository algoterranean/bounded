#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
cd "$here"
for f in TwoSortedSemantics TwoSortedProof V0Syntax; do
  lean --root="$here" -o "$build/$f.olean" "$here/$f.lean"
done
cd "$root/.local/mathlib/mathlib4"
for f in NonstandardArithmetic NonstandardStrings CanonicalStrings BoundedCanonicalTransfer CanonicalV0Proof PowerCut PowerCutProof; do
  lake env lean --root="$here" -o "$build/$f.olean" "$here/$f.lean"
done
if [[ ${1:-} = --audit ]]; then
  python - "$here" "$build" <<'PY'
import pathlib,re,sys
src,out=map(pathlib.Path,sys.argv[1:])
for f in ('StandardV0','MonotoneTV0'):
    s=(src/(f+'.lean')).read_text()
    names=re.findall(r'^theorem (\w+)',s,re.M)
    print(f,len(names),'theorems')
    (out/(f+'.lean')).write_text(s+'\n'+'\n'.join('#print axioms ATG.'+f+'.'+n for n in names)+'\n')
PY
  lake env lean --root="$build" -o "$build/StandardV0.olean" "$build/StandardV0.lean"
  lake env lean "$build/MonotoneTV0.lean"
else
  lake env lean --root="$here" -o "$build/StandardV0.olean" "$here/StandardV0.lean"
  lake env lean "$here/MonotoneTV0.lean"
fi
