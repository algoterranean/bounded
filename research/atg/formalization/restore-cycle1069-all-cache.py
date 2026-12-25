from pathlib import Path
import hashlib,json,subprocess,shutil,tempfile
base=Path.cwd(); src=base/'research/atg/formalization'; dest=Path('/tmp/rebuild1052'); pnp=Path('/tmp/pnptotalsat1065')
dest.mkdir(exist_ok=True); pnp.mkdir(exist_ok=True)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
normal={}; pnps={}; checks=[]
for i in range(1053,1069):
 archive=base/(f'ATG_Lean426_Cache_Cycle{i}.tar.zst' if i==1053 else f'ATG_Lean426_Incremental_Cache_Cycle{i}.tar.zst')
 with tempfile.TemporaryDirectory(prefix='restore1069-') as d:
  t=Path(d)
  subprocess.run(['tar','--zstd','-xf',str(archive),'-C',d],check=True)
  m=json.loads((t/'BUILD_CACHE_MANIFEST.json').read_text())
  assert m['lean_version']=='4.26.0' and m['mathlib_commit']=='2df2f0150c275ad53cb3c90f7c98ec15a56a1a67'
  assert m['count']==len(m['modules'])
  for item in m['modules']+m.get('recovered_older',[]):
   o=t/item['name']; s=src/(o.stem+'.lean'); l=o.with_suffix('.log')
   assert sha(s)==item['source_sha256'], ('source',i,s)
   assert sha(o)==item['olean_sha256'], ('object',i,o)
   if 'log_sha256' in item: assert sha(l)==item['log_sha256'],('log',i,l)
   shutil.copy2(o,dest/o.name)
   if l.exists():shutil.copy2(l,dest/l.name)
   normal[o.stem]=item['source_sha256']
  for item in m.get('pnp_imports',[])+m.get('pnp_totalsat',[]):
   o=t/item['name']; rel=Path(*o.relative_to(t).parts[1:]); s=base/'src'/rel.with_suffix('.lean')
   assert s.exists(),('source missing',i,s)
   h=sha(s)
   if 'source_sha256' in item: assert h==item['source_sha256'],('pnp source',i,s)
   assert sha(o)==item['olean_sha256'],('pnp object',i,o)
   l=t/item['log_name'] if 'log_name' in item else o.with_suffix('.log')
   if 'log_sha256' in item: assert sha(l)==item['log_sha256']
   targets=[pnp/rel]
   if item['name'].startswith('pnp1058/'):targets.append(dest/'pnp1058'/rel)
   for q in targets:
    q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(o,q)
    if l.exists():shutil.copy2(l,q.with_suffix('.log'))
   pnps[str(rel)]=(h,item['olean_sha256'],sha(l) if l.exists() else '')
 print('restored',i,'normal total',len(normal),'PNP total',len(pnps),flush=True)
 checks.append({'cycle':i,'archive_sha256':sha(archive),'normal_modules':len(m['modules']),'recovered':len(m.get('recovered_older',[])),'pnp':len(m.get('pnp_imports',[]))+len(m.get('pnp_totalsat',[]))})
assert len(pnps)==516,len(pnps)
assert (pnp/'PNP/Intuitionistic/TotalSATReduction.olean').exists()
(Path('/tmp/restore1069_manifest.json')).write_text(json.dumps({'archives':checks,'normal':normal,'pnp':pnps},indent=2))
print('PASS',len(normal),len(pnps),flush=True)
