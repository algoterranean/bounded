#!/usr/bin/env python3
"""Parallel exact source DAG rebuild, no source writes. Uses native Lean path."""
import os, sys, pathlib, re, subprocess, time, heapq
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
source=pathlib.Path(__file__).resolve().parent
root=source.parents[2]
cache=pathlib.Path(os.environ.get('ATG_PROOF_CACHE','/tmp/atg-proof-cache'))
cache.mkdir(exist_ok=True)
lean=root/'.local/toolchains/lean-4.26.0-linux/bin/lean'
mathlib=root/'.local/mathlib/mathlib4'
jobs=int(os.environ.get('JOBS','6'))
allfiles={p.stem:p for p in source.glob('*.lean')}
deps={}
foreign={}
for x,p in allfiles.items():
 names=[]
 for line in p.read_text().splitlines():
  m=re.match(r'^\s*import\s+([\w.]+(?:\s+[\w.]+)*)\s*(?:--.*)?$',line)
  if m:names.extend(m.group(1).split())
 deps[x]={m for m in names if m in allfiles}
 foreign[x]={m for m in names if m not in allfiles and not m.startswith(('Init','Lean','Std'))}
targets=sys.argv[1:] or list(allfiles)
for t in targets:
 if t not in allfiles:raise RuntimeError('unknown target '+t)
needed=set()
def visit(t):
 if t in needed:return
 needed.add(t)
 for d in deps[t]:visit(d)
for t in targets:visit(t)
# topological priority based on downstream depth and number of targets.
hops={}
def height(t):
 if t not in hops:hops[t]=1+max((height(d) for d in deps[t]),default=0)
 return hops[t]
for t in needed:height(t)
down={t:set() for t in needed}
for t in needed:
 for d in deps[t]:down[d].add(t)
critical={}
def crit(t):
 if t not in critical:critical[t]=1+max((crit(q) for q in down[t]),default=0)
 return critical[t]
for t in needed:crit(t)
# Lean path from lake, or caller provided. Always put our fresh modules first.
env=os.environ.copy()
env['LEAN_PATH']=str(cache)+(':'+env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
env['PATH']=str(lean.parent)+':'+env.get('PATH','')
def run(t):
 out=cache/(t+'.olean'); log=cache/(t+'.log')
 if out.is_file() and out.stat().st_mtime>=allfiles[t].stat().st_mtime:
  return t,True,'existing'
 with log.open('w') as f:
  p=subprocess.run([str(lean),'--root='+str(source),'-o',str(out),str(allfiles[t])],cwd=mathlib if mathlib.is_dir() else source,env=env,stdout=f,stderr=subprocess.STDOUT)
 data=log.read_text(errors='replace')
 good=p.returncode==0 and 'sorryAx' not in data and 'error:' not in data
 if not good:out.unlink(missing_ok=True)
 return t,good,f'{p.returncode}'
done=set();failed=set();pending=set(needed);running={}
start=time.monotonic()
print('TARGETS',len(targets),'DEPENDENCIES',len(needed),'JOBS',jobs,flush=True)
with ThreadPoolExecutor(max_workers=jobs) as pool:
 while pending or running:
  # prune dependent failures; no unverified dependencies.
  blocked={t for t in pending if deps[t]&failed}
  if blocked:
   pending-=blocked;failed|=blocked
   print('BLOCKED',','.join(sorted(blocked)),flush=True)
  ready=sorted((t for t in pending if deps[t]<=done),key=lambda t:(-crit(t),-len(down[t]),t))
  for t in ready[:max(0,jobs-len(running))]:
   pending.remove(t);running[pool.submit(run,t)]=t
  if not running:
   if pending:print('UNRESOLVED',sorted(pending),flush=True)
   break
  fs,_=wait(running,return_when=FIRST_COMPLETED)
  for f in fs:
   t=running.pop(f)
   try:_,good,res=f.result()
   except Exception as e:good=False;res=str(e)
   (done if good else failed).add(t)
   print('PASS' if good else 'FAIL',t,res,f'({len(done)}/{len(needed)} elapsed {time.monotonic()-start:.1f}s)',flush=True)
print('DONE',len(done),'FAILED',len(failed),'PENDING',len(pending),'seconds',round(time.monotonic()-start,1),flush=True)
sys.exit(bool(failed or pending))
