M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
export LEAN_PATH="${OUT:-/tmp/a3022}:$PWD/../a3014-checked-oleans:${A3006_CACHE:-/tmp/a3006}:${A2998_CACHE:-/tmp/a2998}:$PWD/../a2974-checked-oleans:$PWD/../a2982-checked-oleans:$PWD/../a2990-checked-oleans:$PWD/../recovered-cache/unpacked/seven-2417/olean:$M"
L=../toolchains/lean-4.26.0-linux/bin/lean
