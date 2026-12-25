#!/usr/bin/env python3
"""Pinned original source dependency rebuild, no source edits.
Use an exact source tree containing src/PNP (or frozen package root).
Cached modules must match their immutable frozen source hashes."""
from pathlib import Path
import re,hashlib,subprocess,os,sys,shutil
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
here=Path(__file__).resolve().parent
root=here.parents[2]
src=Path(os.environ.get('PNP_SOURCE',str(root/'src')))
out=Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/pnptotalsat1065').resolve();out.mkdir(parents=True,exist_ok=True)
cache=Path(os.environ.get('PNP_CACHE','/tmp/rebuild1052/pnp1058'))
lean=root/'.local/toolchains/lean-4.26.0-linux/bin/lean'
def rel(m):return Path(*m.split('.')).with_suffix('.lean')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
mods={}
def visit(m):
 if m in mods:return
 p=src/rel(m); assert p.exists(),p
 ds=set()
 for l in p.read_text().splitlines():
  if q:=re.match(r'^\s*import\s+([\w.]+(?:\s+[\w.]+)*)\s*(?:--.*)?$',l):
   ds.update(n for n in q.group(1).split() if n.startswith('PNP.'))
 mods[m]=ds
 for d in ds:visit(d)
visit('PNP.Intuitionistic.TotalSATReduction')
source_hash={m:sha(src/rel(m)) for m in mods}
(out/'SOURCE_SHA256SUMS').write_text(''.join(f'{h}  {rel(m)}\n' for m,h in sorted(source_hash.items())))
frozen=[here/'pnp_frozen',here/'pnp_frozen_extra1061']
done=set()
manifest=out/'CACHE_MANIFEST.tsv'
resume={}
if manifest.exists():
 for line in manifest.read_text().splitlines():
  v=line.split('\t')
  if len(v)==4:resume[v[0]]=v[1:]
for m in mods:
 old=resume.get(m)
 dst=out/rel(m).with_suffix('.olean')
 if old and old[2]=='REBUILT' and old[0]==source_hash[m] and dst.exists() and sha(dst)==old[1]:
  done.add(m)
  continue
 co=cache/rel(m).with_suffix('.olean')
 if not co.exists():continue
 fp=next((f/rel(m) for f in frozen if (f/rel(m)).exists()),None)
 assert fp and sha(fp)==source_hash[m],('unverified cached source',m)
 dst=out/rel(m).with_suffix('.olean');dst.parent.mkdir(parents=True,exist_ok=True)
 shutil.copy2(co,dst)
 done.add(m)
def compile(m):
 p=src/rel(m);o=out/rel(m).with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 env=dict(os.environ,PATH=str(lean.parent)+':'+os.environ['PATH'],LEAN_PATH=str(out))
 log=o.with_suffix('.log')
 stack=int(os.environ.get('PNP_LEAN_TSTACK','65536'))
 with log.open('w') as f:r=subprocess.run([str(lean),'--tstack='+str(stack),'--root='+str(src),'-o',str(o),str(p)],env=env,stdout=f,stderr=subprocess.STDOUT)
 text=log.read_text(errors='replace')
 ok=r.returncode==0 and 'error:' not in text and 'sorryAx' not in text and sha(p)==source_hash[m]
 if not ok:o.unlink(missing_ok=True)
 return m,ok,sha(o) if ok else '',log
print('Closure',len(mods),'cached exact',len(done),'missing',len(mods)-len(done),flush=True)
(out/'CACHE_MANIFEST.tsv').unlink(missing_ok=True)
for m in sorted(done):
 co=out/rel(m).with_suffix('.olean')
 kind='REBUILT' if resume.get(m,[None,None,None])[2]=='REBUILT' else 'CACHED'
 with manifest.open('a') as f:f.write(f'{m}\t{source_hash[m]}\t{sha(co)}\t{kind}\n')
pending=set(mods)-done;fail=set();active={};jobs=int(os.environ.get('PNP_BUILD_JOBS','2'))
with ThreadPoolExecutor(max_workers=jobs) as pool:
 while pending or active:
  blocked={k for k in pending if fail&mods[k]};pending-=blocked;fail|=blocked
  ready=sorted(m for m in pending if mods[m]<=done)
  for m in ready[:jobs-len(active)]:pending.remove(m);active[pool.submit(compile,m)]=m
  if not active:break
  fs,_=wait(active,return_when=FIRST_COMPLETED)
  for f in fs:
   active.pop(f);m,ok,h,log=f.result();(done if ok else fail).add(m)
   print('PASS' if ok else 'FAIL',m,len(done),'/',len(mods),flush=True)
   if ok:
    with (out/'CACHE_MANIFEST.tsv').open('a') as g:g.write(f'{m}\t{source_hash[m]}\t{h}\tREBUILT\n')
   else:print(log.read_text()[-3000:],flush=True)
print('DONE',len(done),'of',len(mods),'failed',len(fail),'pending',len(pending),flush=True)
if fail or pending:sys.exit(1)
