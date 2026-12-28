#!/usr/bin/env bash
# From scratch, no network or Mathlib. Arguments: Lean 4.26.0 executable,
# new empty build path. All compiled output goes to that path.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cont=$(cd "$here/../.." && pwd)
lean=$(realpath "$1")
build=$(realpath -m "$2")
python "$cont/C1329_C1336/E1333/replay_std_native.py" --lean "$lean" --build "$build"
export LEAN_PATH="$build"
mods=(
  C1337_C1344/E1341/WidthRegister C1337_C1344/E1341/WidthBodyLink
  C1345_C1352/E1349/UnaryHalve C1353_C1360/E1357/OriginalHeader
  C1361_C1368/E1365/ThresholdNative C1361_C1368/E1365/ThresholdLink
  C1369_C1376/E1374/PassLive C1369_C1376/E1374/CyclicHalve
  C1377_C1384/E1381/CountedCycle C1385_C1392/E1389/CursorCycle
  C1385_C1392/E1389/HeaderCursorLink C1385_C1392/E1389/SuffixReader
  C1393_C1400/E1397/CursorLive C1393_C1400/E1397/OrientationDispatch
  C1393_C1400/E1397/ReaderLive C1393_C1400/E1397/DispatchReaderLink
  C1393_C1400/E1397/HeaderReadableLink C1401_C1408/E1405/BinaryPulse
  C1401_C1408/E1405/PulseArithmetic C1409_C1416/E1413/PulseLive
  C1409_C1416/E1413/RawPulseDriver C1409_C1416/E1413/ModeRun
  C1409_C1416/E1413/RawRewind
  C1417_C1424/E1422/ModeCleanup C1417_C1424/E1422/ResourceBudget
  C1417_C1424/E1422/ModeLive C1417_C1424/E1422/ModeCleanLink
)
for m in "${mods[@]}"; do
  log="$build/${m##*/}.log"
  "$lean" -o "$build/${m##*/}.olean" "$cont/$m.lean" > "$log" 2>&1
  if grep -q sorryAx "$log"; then cat "$log"; exit 1; fi
  echo "PASS $m"
done
