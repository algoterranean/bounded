from pathlib import Path
import re,hashlib,subprocess,os,sys
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
root=Path.cwd(); src=root/'research/atg/formalization'; dest=Path('/tmp/audit1076')
prior=(src/'FIFTIETH_PASS_AUDIT.txt').read_text().rsplit('=== Final source hashes',1)[-1]
old={n:h for h,n in re.findall(r'^([a-f0-9]{64})\s+\d+\s+(\S+\.lean)$',prior,re.M)}
files={p.stem:p for p in src.glob('*.lean')}
deps={k:{n for l in p.read_text().splitlines() if (m:=re.match(r'^\s*import\s+([\w.]+(?:\s+[\w.]+)*)\s*(?:--.*)?$',l)) for n in m.group(1).split() if n in files} for k,p in files.items()}
status={}
for l in (dest/'replay.status').read_text().splitlines():
 z=l.split()
 if len(z)==3:status[z[0]]=z[1:]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
new={k for k,p in files.items() if p.name not in old}
if sys.argv[1:]:new = set(sys.argv[1:]) & files.keys()
ext=["/tmp/audit1075","/tmp/audit1074","/tmp/audit1073","/tmp/audit1072",'/tmp/rebuild1052','/tmp/pnptotalsat1065','/tmp/rebuild1052/pnp1058']
needed=set();seen=set()
def visit(k):
 if k in seen:return
 seen.add(k)
 for d in deps[k]:visit(d)
 if files[k].name in old:
  assert sha(files[k])==old[files[k].name], k+' changed prior source'
  if any((Path(d)/(k+'.olean')).exists() for d in [str(dest)]+ext):return
 if files[k].name not in old and status.get(k)==['EXIT=0',sha(files[k])] and (dest/(k+'.olean')).exists():return
 needed.add(k)
for k in new:visit(k)
def closure(k):
 a=set()
 def go(i):
  for d in deps[i]:
   if d not in a:a.add(d);go(d)
 go(k);return a
allDeps={k:closure(k)&needed for k in needed}
print('PENDING',len(needed),sorted(needed),flush=True)
lean=root/'.local/toolchains/lean-4.26.0-linux/bin/lean';math=root/'.local/mathlib/mathlib4'
env=os.environ.copy();env['PATH']=str(lean.parent)+':'+env['PATH'];base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=math,env=env,text=True).strip();env['LEAN_PATH']=base+':'+str(dest)+':'+':'.join(ext)
def run(k):
 p=files[k];h=sha(p);log=dest/(k+'.log');out=dest/(k+'.olean')
 with log.open('w') as f:r=subprocess.run([str(lean),'--root='+str(src),'-o',str(out),str(p)],cwd=math,env=env,stdout=f,stderr=subprocess.STDOUT)
 txt=log.read_text(errors='replace');ok=r.returncode==0 and sha(p)==h and 'error:' not in txt and 'sorryAx' not in txt and "declaration uses 'sorry'" not in txt
 if not ok:out.unlink(missing_ok=True)
 return k,ok,h,r.returncode
pending=needed.copy();done=set();fail=set();active={};jobs=int(os.environ.get('JOBS','3'))
with ThreadPoolExecutor(max_workers=jobs) as pool:
 while pending or active:
  blocked={k for k in pending if fail&allDeps[k]};pending-=blocked;fail|=blocked
  ready=sorted(k for k in pending if allDeps[k]<=done)
  for k in ready[:jobs-len(active)]:pending.remove(k);active[pool.submit(run,k)]=k
  if not active:break
  fs,_=wait(active,return_when=FIRST_COMPLETED)
  for f in fs:
   k=active.pop(f);k,ok,h,rc=f.result();(done if ok else fail).add(k)
   with (dest/'replay.status').open('a') as o:o.write(f'{k} EXIT={0 if ok else 1} {h}\n')
   print(k,'PASS' if ok else 'FAIL',h,rc,flush=True)
print('DONE',len(done),'FAIL',sorted(fail),'PENDING',sorted(pending),flush=True)
