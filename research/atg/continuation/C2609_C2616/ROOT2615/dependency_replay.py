from pathlib import Path
import os,subprocess,re
root=Path('/workspace/scratch/b5b7365c2bdb/bounded-repro')
hist=root.parent/'recovered-cache/unpacked/seven-2417/olean'
out=Path('/tmp/key2615/olean');out.mkdir(exist_ok=True)
lean=root.parent/'toolchains/lean-4.26.0-linux/bin/lean'
ml=(root/'.replication/mathlib-restoration/lean-path.txt').read_text().strip()
paths=[]
for p in ['C2425_C2432/ROOT2431','C2425_C2432/G2428','C2417_C2424/G2420','C2417_C2424','C2425_C2432']:
 paths.append(root/'research/atg/continuation'/p)
paths.append(root/'research/atg/formalization')
source={}
for d in paths:
 for p in d.rglob('*.lean'):
  source.setdefault(p.stem,p)
logdir=root/'research/atg/continuation/C2609_C2616/ROOT2615'
seen=set()
env=dict(os.environ,LEAN_PATH=f'{out}:{hist}:{ml}')
def go(m):
 if m in seen or (out/(m+'.olean')).exists():return
 seen.add(m)
 if (hist/Path(*m.split('.')).with_suffix('.olean')).is_file():return
 p=source.get(m)
 if not p:return
 for l in p.read_text().splitlines():
  if l.startswith('import '):
   for x in l.split()[1:]:
    if re.fullmatch(r'[A-Za-z0-9_.]+',x):go(x)
 print('compile',m,p.relative_to(root),flush=True)
 with (logdir/(m+'-dependency.log')).open('w') as f:
  r=subprocess.run([str(lean),'-o',str(out/(m+'.olean')),str(p)],env=env,stdout=f,stderr=subprocess.STDOUT)
  if r.returncode: raise SystemExit(f'failed {m}')
for m in ['AdviceInductionBridge','NativeSigma','FullArithOps']:
 go(m)
print('done',len(seen))
