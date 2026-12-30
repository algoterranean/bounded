#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
../../../../../../toolchains/lean-4.26.0-linux/bin/lean -o BankPack2947.olean BankPack2947.lean
