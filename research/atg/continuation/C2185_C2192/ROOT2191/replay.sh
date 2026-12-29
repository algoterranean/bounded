#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../../../../.."
D=research/atg/continuation/C2185_C2192/ROOT2191
L="$PWD/../toolchains/lean-4.26.0-linux/bin/lean"
python "$D/extract.py"
python "$D/fixtures.py"
{ cat /tmp/ROOT2191SemBase.lean "$D/Parser.lean" "$D/Semantics.lean"; } >/tmp/ROOT2191Sem-replay.lean
"$L" /tmp/ROOT2191Sem-replay.lean
{ cat /tmp/ROOT2191ParserBase.lean "$D/Parser.lean" "$D/Export.lean" "$D/Controls.lean"; } >/tmp/ROOT2191Parser-replay.lean
"$L" /tmp/ROOT2191Parser-replay.lean
python "$D/ast_check.py"
