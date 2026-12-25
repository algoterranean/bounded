#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
cd "$root"
sha256sum -c <<'HASHES'
a11dee9ab6810f0c19c8d91033c4f7c8bd84888d788bb5be7ab01d5845254c3d  Lean426_Official_Linux.part00
be4c2fdd9e7837edc665b742fb22485c35c3bc5064de644a3fa41cd493a9ad5d  Lean426_Official_Linux.part01
142c2b023de4f5ea7aa1b5b6a535c9df232982662bc24b7033407a12826a5f10  Lean426_Official_Linux.part02
12f68e18f00e93d43f964af2ede244babed972892c0e2bb8323d14a46c2b721f  Mathlib426_Official_SourceAndCache.tar.zst
HASHES
if [[ ! -x "$root/.local/toolchains/lean-4.26.0-linux/bin/lean" ]]; then
  cat Lean426_Official_Linux.part{00,01,02} >/tmp/lean426.tar.zst
  echo '873c252b1c6b1392e5720ad8d5a137aabbe72c9f96a930fdb5a1dd1ddc5da454  /tmp/lean426.tar.zst' | sha256sum -c
  mkdir -p .local/toolchains
  tar --zstd -xf /tmp/lean426.tar.zst -C .local/toolchains
fi
if [[ ! -d .local/mathlib/mathlib4/.git ]]; then
  mkdir -p .local/mathlib
  tar --zstd -xf Mathlib426_Official_SourceAndCache.tar.zst -C .local/mathlib
fi
export PATH="$root/.local/toolchains/lean-4.26.0-linux/bin:$PATH"
export MATHLIB_CACHE_DIR="$root/.local/mathlib/cache"
lean --version | grep 'version 4.26.0'
test "$(git -C .local/mathlib/mathlib4 rev-parse HEAD)" = 2df2f0150c275ad53cb3c90f7c98ec15a56a1a67
test "$(git -C .local/mathlib/mathlib4/.lake/packages/proofwidgets describe --tags --exact-match)" = v0.0.83
bash "$here/install-mathlib426.sh"
cd .local/mathlib/mathlib4
lake exe cache get Mathlib/Data/Fintype/CardEmbedding.lean
test -f .lake/build/lib/lean/Mathlib/Computability/TuringDegree.olean
