#!/usr/bin/env python3
"""Restore a previously independently checked/rebuilt proof cache after a workspace reset.

Run only with the recorded Library archive SHA256 and after restoring the matching
source archive and the official pinned Lean/Mathlib toolchain. Re-cache no source
whose hash differs, and never infer theorem correctness from cache presence alone.
"""
import argparse, hashlib, json, os, pathlib, subprocess, tarfile, tempfile
parser=argparse.ArgumentParser()
parser.add_argument('archive',type=pathlib.Path)
parser.add_argument('sha256')
parser.add_argument('--cache',type=pathlib.Path,default=pathlib.Path('/tmp/rebuild1052'))
a=parser.parse_args()
source=pathlib.Path(__file__).resolve().parent
root=source.parent.parent.parent
lean=root/'.local/toolchains/lean-4.26.0-linux/bin/lean'
mathlib=root/'.local/mathlib/mathlib4'
def digest_file(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  while chunk:=f.read(2**20):h.update(chunk)
 return h.hexdigest()
assert digest_file(a.archive)==a.sha256,'archive SHA mismatch'
assert 'version 4.26.0' in subprocess.check_output([str(lean),'--version'],text=True),'wrong Lean'
assert subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()=='2df2f0150c275ad53cb3c90f7c98ec15a56a1a67','wrong Mathlib'
a.cache.mkdir(parents=True,exist_ok=True)
with tempfile.TemporaryDirectory(dir='/tmp') as d:
 tmp=pathlib.Path(d)/'cache.tar'
 with tmp.open('wb') as f:subprocess.run(['zstd','-d','-c',str(a.archive.resolve())],stdout=f,check=True)
 with tarfile.open(tmp,'r') as z:
  manifest=json.load(z.extractfile('BUILD_CACHE_MANIFEST.json'))
  assert manifest['lean_version']=='4.26.0' and manifest['mathlib_commit']=='2df2f0150c275ad53cb3c90f7c98ec15a56a1a67'
  assert manifest['count']==len(manifest['modules'])
  restored=[];skipped=[]
  for r in manifest['modules']:
   name=r['name'];assert name==pathlib.Path(name).name and name.endswith('.olean')
   p=source/(pathlib.Path(name).stem+'.lean')
   if not p.is_file() or digest_file(p)!=r['source_sha256']:
    skipped.append(name);continue
   log=pathlib.Path(name).with_suffix('.log').name
   for n,k in [(name,'olean_sha256'),(log,'log_sha256')]:
    member=z.getmember(n);assert member.isfile()
    data=z.extractfile(member).read()
    assert hashlib.sha256(data).hexdigest()==r[k],f'corrupt {n}'
    target=a.cache/n;target.write_bytes(data);os.utime(target,None)
   restored.append(name)
 print('Restored exact cache entries:',len(restored),'skipped because source changed:',len(skipped))
