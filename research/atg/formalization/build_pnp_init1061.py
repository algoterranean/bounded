import pathlib,re,subprocess,os,concurrent.futures,sys
base=pathlib.Path(__file__).resolve().parents[3]
roots=[pathlib.Path(__file__).resolve().parent/'pnp_frozen',pathlib.Path(__file__).resolve().parent/'pnp_frozen_extra1061']; out=pathlib.Path(sys.argv[1] if len(sys.argv)>1 else '/tmp/pnp1058').resolve()
mods={}
def locate(p):
 for root in roots:
  if (root/p).exists():return root
 raise FileNotFoundError(p)
def dep(m):
 if m in mods:return
 rel=pathlib.Path(*m.split('.')).with_suffix('.lean');p=locate(rel)/rel
 if not p.exists():raise FileNotFoundError(p)
 mods[m]=set(re.findall(r'^import\s+(PNP[^\s]*)',p.read_text(),re.M))
 for i in mods[m]:dep(i)
for target in ['PNP.Intuitionistic.CNFSAT','PNP.Complexity.CleanReductions','PNP.Intuitionistic.MachineComplexity','PNP.TM.Repeat','PNP.TM.FiniteDispatch','PNP.Complexity.VerifierToNP']:
 dep(target)
env=dict(os.environ,PATH=str(base/'.local/toolchains/lean-4.26.0-linux/bin')+':'+os.environ['PATH'],LEAN_PATH=str(out))
def build(m):
 p=pathlib.Path(*m.split('.')).with_suffix('.lean');root=locate(p); o=out/p.with_suffix('.olean');o.parent.mkdir(parents=True,exist_ok=True)
 r=subprocess.run(['lean','--root='+str(root),'-o',str(o),str(root/p)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if r.returncode:print('FAIL',m,r.stdout.decode(),flush=True);return False
 print('OK',m,flush=True); return True
done=set(m for m in mods if (out/pathlib.Path(*m.split(".")).with_suffix(".olean")).exists()); active={}
with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('PNP_BUILD_JOBS','8'))) as e:
 while len(done)<len(mods):
  for m,d in mods.items():
   if m not in done and m not in active and d<=done: active[m]=e.submit(build,m)
  if not active:raise Exception('deadlock')
  n=concurrent.futures.wait(active.values(),return_when=concurrent.futures.FIRST_COMPLETED)[0]
  for m,f in list(active.items()):
   if f in n:
    if not f.result(): raise Exception(m)
    done.add(m);del active[m]
