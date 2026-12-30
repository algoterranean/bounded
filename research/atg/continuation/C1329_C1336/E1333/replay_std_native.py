#!/usr/bin/env python3
"""Replay the E1276–E1333 actual native status/record/wire proof path.

No Lake, network, Mathlib, or WRep draft import is used. Give a new
build directory and a Lean 4.26.0 executable; all artifacts remain in
that directory. --with-sat-controls runs additional expensive actual
SAT finite executions; the proof modules always run.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ATG = HERE.parents[2]
F = ATG / "formalization"
C = ATG / "continuation"

PINNED = [
    "PaperI", "PaperIILoader", "PaperII",
    "PaperIIComparator", "PaperIIKeyMove", "PaperIIFiniteList",
    "PaperIIGeneratedList", "PaperIIDynamicStages", "PaperIIDynamicLCC",
    "PaperIILiteralVerifier", "PaperIIFixedInput", "PaperIILiteralGenerator",
    "PaperIILiteralCandidate", "PaperIIFairProducer",
    "PaperIINormalizedSearch", "PaperIINormalizedCleanup",
    "PaperIINormalizedFair", "PaperIIDynamicVerifier", "PaperIIDynamicPositive",
]
CONTINUATION = [
    "C1273_C1280/E1276/FirstTerminalNative.lean",
    "C1281_C1288/E1284/CanonicalDeadline.lean",
    "C1289_C1296/E1292/CappedSourceResult.lean",
    "C1297_C1304/E1300/PhysicalSourceFlag.lean",
    "C1305_C1312/E1308/StatusStrip.lean",
    "C1313_C1320/E1317/GatedContinuation.lean",
    "C1313_C1320/E1317/StatusSAT.lean",
    "C1321_C1328/E1325/StatusRecord.lean",
    "C1321_C1328/E1325/FlaggedWire.lean",
    "C1329_C1336/E1333/RowPadNative.lean",
]
CONTROL = "C1313_C1320/E1317/StatusSATControls.lean"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--with-sat-controls", action="store_true")
    args = parser.parse_args()
    build = args.build.resolve()
    if build.exists() and any(build.iterdir()):
        parser.error("use a fresh empty build directory; existing artifacts are never deleted")
    build.mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = str(build)
    ver = subprocess.run([args.lean, "--version"], check=True, capture_output=True, text=True, env=env).stdout.strip()
    if "Lean (version 4.26.0," not in ver:
        parser.error(f"expected Lean 4.26.0, observed {ver}")
    print(ver, flush=True)
    sources = [F / (name + ".lean") for name in PINNED]
    sources += [C / name for name in CONTINUATION]
    if args.with_sat_controls:
        sources.append(C / CONTROL)
    entries = []
    for p in sources:
        row = {
            "module": p.stem,
            "path": str(p.relative_to(ATG)),
            "sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
        }
        entries.append(row)
    (build / "source_manifest.json").write_text(json.dumps(entries, indent=2) + "\n")
    total = time.monotonic()
    for p, entry in zip(sources, entries):
        start = time.monotonic()
        log = build / (p.stem + ".log")
        cmd = [args.lean, "-o", str(build / (p.stem + ".olean")), str(p)]
        with log.open("wb") as out:
            ret = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, env=env).returncode
        data = log.read_text(errors="replace")
        # A nonzero exit, or an axiom probe reporting sorryAx, is a failed replay.
        if ret or "sorryAx" in data:
            print(f"FAIL {entry['module']} (exit={ret}); {log}", flush=True)
            print(data[-6000:])
            return 1
        print(f"PASS {entry['module']} {time.monotonic()-start:.1f}s", flush=True)
    print(f"PASS all {len(sources)} modules in {time.monotonic()-total:.1f}s", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
