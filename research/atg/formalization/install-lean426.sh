#!/usr/bin/env bash
# Standalone pinned official release. No project pins or global PATH edits.
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
root=$(cd -- "$here/../../.." && pwd)
base=${1:-$root/.local/toolchains}
[[ $(uname -m) = x86_64 ]] && [[ $(uname -s) = Linux ]] || { echo 'Expected Linux x86_64'; exit 1; }
asset=lean-4.26.0-linux.tar.zst
sha=873c252b1c6b1392e5720ad8d5a137aabbe72c9f96a930fdb5a1dd1ddc5da454
mkdir -p "$base"
cd "$base"
if [[ ! -f "$asset" ]]; then
  curl --fail --location --retry 3 --output "$asset.part" "https://github.com/leanprover/lean4/releases/download/v4.26.0/$asset"
  mv "$asset.part" "$asset"
fi
printf '%s  %s\n' "$sha" "$asset" | sha256sum -c -
if [[ ! -x lean-4.26.0-linux/bin/lean ]]; then
  tar --zstd -xf "$asset"
fi
./lean-4.26.0-linux/bin/lean --version
./lean-4.26.0-linux/bin/lake --version
printf 'export PATH=%q/bin:$PATH\n' "$PWD/lean-4.26.0-linux"
