#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
../../../../../../toolchains/lean-4.26.0-linux/bin/lean -o CofinalRoster2923.olean CofinalRoster2923.lean
