#!/usr/bin/env python3
"""Assemble exact original PNP SAT-NPcompleteness dependency closure from
the three immutable frozen bundles, verifying every source hash.
No compiler shortcuts, edits, or new theorem claims.
"""
import argparse, hashlib, pathlib, shutil
here=pathlib.Path(__file__).resolve().parent
args=argparse.ArgumentParser()
args.add_argument('out',type=pathlib.Path)
a=args.parse_args()
bundles=[here/'pnp_frozen',here/'pnp_frozen_extra1061',here/'pnp_frozen_extra1065']
manifest=bundles[-1]/'FULL_SOURCE_SHA256SUMS'
rows=manifest.read_text().splitlines()
for row in rows:
    expected, rel=row.split('  ',1)
    matches=[base/rel for base in bundles if (base/rel).is_file()]
    if len(matches)!=1: raise RuntimeError(f'{rel}: expected exact one bundled source, got {matches}')
    src=matches[0]
    assert hashlib.sha256(src.read_bytes()).hexdigest()==expected, str(src)
    dest=a.out/rel
    dest.parent.mkdir(parents=True,exist_ok=True)
    if dest.exists() and hashlib.sha256(dest.read_bytes()).hexdigest()!=expected:
        raise RuntimeError(f'refusing to replace different source: {dest}')
    shutil.copyfile(src,dest)
    assert hashlib.sha256(dest.read_bytes()).hexdigest()==expected, str(dest)
print(f'Verified immutable original SAT NPcomplete closure: {len(rows)} Lean sources')
