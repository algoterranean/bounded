#!/usr/bin/env python3
"""Replay new cycle Lean files with pinned original dependency source and Lean 4.26."""
import pathlib, os, re, subprocess, tempfile, sys
here = pathlib.Path(__file__).resolve().parent
repo = here.parents[3]
formal = here.parent.parent / 'formalization'
if not formal.is_dir(): raise SystemExit(f'no source: {formal}')
lean = pathlib.Path(os.environ.get('LEAN', str(repo.parent/'toolchains/lean-4.26.0-linux/bin/lean')))
roots = [formal, here.parent/'C1273_C1280'/'E1276', here.parent/'C1281_C1288'/'E1284', here.parent/'C1289_C1296'/'E1292', here.parent/'C1305_C1312'/'E1308', here.parent/'C1297_C1304'/'E1300', here.parent/'C1313_C1320'/'E1317', here]
sources = {}
for root in roots:
    for file in root.rglob('*.lean'):
        sources[file.stem] = file
done = set()
with tempfile.TemporaryDirectory(prefix='atg1320-replay-') as td:
    env = dict(os.environ, LEAN_PATH=td)
    def run(name):
        if name in done or name not in sources: return
        f=sources[name]
        for line in f.read_text().splitlines():
            if line.startswith('import '):
                for dep in line[7:].split(): run(dep)
        print('REPLAY',f.relative_to(repo),flush=True)
        res=subprocess.run([str(lean),'-o',td+'/'+name+'.olean',f.name],cwd=f.parent,env=env,capture_output=True,text=True)
        print(res.stdout+res.stderr,end='',flush=True)
        if res.returncode: raise SystemExit(res.returncode)
        done.add(name)
    for f in sorted(here.glob('*/*.lean')):

        if 'Draft' not in f.stem: run(f.stem)
        else: print('NOT REPLAYED (heavy imports unavailable):',f.name,flush=True)
    print('TOTAL COMPILED MODULES',len(done),flush=True)
