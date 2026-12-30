#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=/workspace/scratch/b5b7365c2bdb/recovered-cache/unpacked/seven-2417/olean
../../../../../../toolchains/lean-4.26.0-linux/bin/lean -o CryptoWindow2939.olean CryptoWindow2939.lean
