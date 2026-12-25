#!/usr/bin/env python3
"""Restore extra previously verified source dependencies rebuilt after a reset.
Only use after independently verifying the checkpoint source archive."""
import argparse, hashlib, json, pathlib, subprocess, tempfile, tarfile
p=argparse.ArgumentParser()
p.add_argument('archive',type=pathlib.Path)
p.add_argument('--sha256',required=True)
p.add_argument('--source',type=pathlib.Path,default=pathlib.Path(__file__).parent)
p.add_argument('--cache',type=pathlib.Path,default=pathlib.Path('/tmp/rebuild1052'))
a=p.parse_args()
digest=lambda b:hashlib.sha256(b).hexdigest()
assert digest(a.archive.read_bytes())==a.sha256
a.cache.mkdir(parents=True,exist_ok=True)
with tempfile.NamedTemporaryFile(suffix='.tar') as f:
    subprocess.run(['zstd','-q','-d','-f',str(a.archive),'-o',f.name],check=True)
    with tarfile.open(f.name) as t:
        manifest=json.load(t.extractfile('BUILD_CACHE_MANIFEST.json'))
        assert manifest['lean_version']=='4.26.0' and manifest['mathlib_commit']=='2df2f0150c275ad53cb3c90f7c98ec15a56a1a67'
        for entry in manifest.get('recovered_older',[]):
            rel=pathlib.PurePosixPath(entry['name'])
            assert len(rel.parts)==2 and rel.parts[0]=='recovered_older' and rel.suffix=='.olean'
            assert digest((a.source/rel.with_suffix('.lean').name).read_bytes())==entry['source_sha256']
            blob=t.extractfile(entry['name']).read()
            assert digest(blob)==entry['olean_sha256']
            (a.cache/rel.name).write_bytes(blob)
        print('Restored',len(manifest.get('recovered_older',[])),'older exact source dependencies')
