from pathlib import Path
import re,hashlib,subprocess,os,concurrent.futures,json,time
root=Path('/workspace/scratch/b5b7365c2bdb'); src=root/'research/atg/formalization'; dest=Path('/tmp/audit1082');dest.mkdir(exist_ok=True)
prev={m[3]:(m[1],int(m[2])) for m in re.finditer(r'^([0-9a-f]{64})\s+(\d+)\s+(\S+\.lean)$',(src/'FIFTYSIXTH_PASS_AUDIT.txt').read_text(),re.M)}
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert len(prev)==1948 and sum(v[1] for v in prev.values())==14858
changed=[n for n,(h,_) in prev.items() if not (src/n).exists() or sha(src/n)!=h]
assert not changed,changed
paths={p.stem:p for p in src.glob('PaperIV*1082*.lean')}; deps={n:set(re.findall(r'^import\s+([A-Za-z0-9_.]+)',p.read_text(),re.M))&paths.keys() for n,p in paths.items()};print('Prior exact verified',len(prev),'new candidates',len(paths),flush=True)
env=os.environ.copy();env['PATH']=str(root/'.local/toolchains/lean-4.26.0-linux/bin')+':'+env['PATH'];env['LEAN_PATH']=f'{dest}:/tmp/pnptotalsat1065:/tmp/rebuild1052:/tmp/audit1077:/tmp/audit1078:/tmp/audit1079:/tmp/audit1080:/tmp/audit1081';cwd=root/'.local/mathlib/mathlib4'
results={}
prior_run=Path("/tmp/audit1082-results.json")
if prior_run.is_file():
 for n,v in json.loads(prior_run.read_text()).items():
  if n in paths and v["pass"] and v["source_sha256"]==sha(paths[n]) and (dest/(n+".olean")).exists() and v["olean_sha256"]==sha(dest/(n+".olean")):results[n]=v
 while True:
  bad=[n for n in results if not deps[n]<=results.keys()]
  if not bad:break
  for n in bad:del results[n]
print("reusing independent exact results",len(results),flush=True)
def run(n):
 p=paths[n];h=sha(p);cmd=['lake','env','lean',f'--root={src}','-o',str(dest/(n+'.olean')),str(p)];r=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);s=r.stdout.decode();(dest/(n+'.log')).write_text(s);passed=r.returncode==0 and 'sorryAx' not in s and 'error:' not in s and h==sha(p); count=len(re.findall(r'^\x27[^\n]+\x27 (?:depends on axioms|does not depend on any axioms)',s,re.M));print(n,passed,count,flush=True);return n,{'source_sha256':h,'pass':passed,'count':count,'log':s,'olean_sha256':sha(dest/(n+'.olean')) if passed else None}
while len(results)<len(paths):
 ready=[n for n in paths if n not in results and deps[n]<=results.keys() and all(results[d]['pass'] for d in deps[n])]
 if not ready: break
 with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
  for n,r in ex.map(run,ready):results[n]=r
json.dump(results,open('/tmp/audit1082-results.json','w'),indent=2)
