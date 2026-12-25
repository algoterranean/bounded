#!/usr/bin/env python3
"""Verify a stable manifest-bound partial original SAT NP-complete build.
This does not trust orphan outputs or count unbuilt dependencies.
Run only against a stopped scheduler for a durable freeze.
"""
import argparse
import hashlib
from pathlib import Path
import re

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("source", type=Path)
parser.add_argument("build", type=Path)
a = parser.parse_args()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def rel(module, ext):
    return Path(*module.split(".")).with_suffix(ext)

expected = {}
full_manifest = here / "pnp_frozen_extra1065" / "FULL_SOURCE_SHA256SUMS"
for line in full_manifest.read_text().splitlines():
    h, path = line.split("  ", 1)
    mod = ".".join(Path(path).with_suffix("").parts)
    assert mod not in expected
    expected[mod] = h
assert len(expected) == 516

actual = {}
for line in (a.build / "CACHE_MANIFEST.tsv").read_text().splitlines():
    mod, h, obj, kind = line.split("\t")
    assert mod in expected and mod not in actual
    assert kind in ("CACHED", "REBUILT")
    assert h == expected[mod], (mod, "source manifest mismatch")
    assert sha(a.source / rel(mod, ".lean")) == h, (mod, "source changed")
    assert sha(a.build / rel(mod, ".olean")) == obj, (mod, "object changed")
    actual[mod] = (kind, obj)

for mod, (kind, obj) in actual.items():
    f = a.source / rel(mod, ".lean")
    for line in f.read_text().splitlines():
        m = re.match(r"^\s*import\s+([\w.]+(?:\s+[\w.]+)*)\s*(?:--.*)?$", line)
        if m:
            for dep in m.group(1).split():
                if dep.startswith("PNP."):
                    assert dep in actual, (mod, "missing dependency", dep)
    if kind == "REBUILT":
        # Earlier completed-module logs are retained along with exact objects.
        log = a.build / rel(mod, ".log")
        assert log.is_file(), (mod, "missing compiler log")
        text = log.read_text(errors="replace")
        assert "error:" not in text and "sorryAx" not in text, (mod, "compiler diagnostic")
orphans = [p for p in a.build.rglob("*.olean") if ".".join(p.relative_to(a.build).with_suffix("").parts) not in actual]
rebuilt = sum(k == "REBUILT" for k, _ in actual.values())
print(f"VERIFIED {len(actual)}/516 completed; {rebuilt} rebuilt, {len(actual)-rebuilt} exact cached; {len(orphans)} orphan objects excluded")
print("Manifest SHA256", sha(a.build / "CACHE_MANIFEST.tsv"))
