#!/usr/bin/env python3
"""Verify committed archive files and lossless compressed representations."""
import gzip, hashlib, json
from pathlib import Path
root = Path(__file__).resolve().parents[1]
atg = root / "research/atg"
transforms = json.loads((root / "ARCHIVE_TRANSFORMATIONS.json").read_text())
changes = {x["path"]: x for x in transforms["changes"]}
expected = dict((line.split("  ",1)[1], line.split("  ",1)[0])
                for line in (atg/"SHA256SUMS.txt").read_text().splitlines())
assert len(expected) == transforms["original_manifest_entries"]
checked = 0
for rel, digest in expected.items():
    p = atg / rel
    if rel in changes and not p.exists():
        info = changes[rel]
        assert info["sha256"] == digest
        if "stored_path" not in info:
            print(f"Documented omission (compiled cache): {rel}")
            continue
        with gzip.open(atg/info["stored_path"], "rb") as fp:
            actual = hashlib.file_digest(fp, "sha256").hexdigest()
    else:
        with p.open("rb") as fp:
            actual = hashlib.file_digest(fp, "sha256").hexdigest()
    if actual != digest:
        raise SystemExit(f"SHA mismatch: {rel}")
    checked += 1
for line in (atg/"formalization/pnp_frozen_extra1065/FULL_SOURCE_SHA256SUMS").read_text().splitlines():
    digest, rel = line.split("  ",1)
    with (root/rel).open("rb") as fp:
        assert hashlib.file_digest(fp, "sha256").hexdigest() == digest, rel
for p in (root/"papers").iterdir():
    if p.suffix in {".tex",".pdf"}:
        assert p.read_bytes() == (atg/"manuscripts"/p.name).read_bytes(), p
print(f"Verified {checked} archived entries, 516 merged PNP sources, and all front-page manuscripts.")
