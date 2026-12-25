#!/usr/bin/env python3
"""Restore original PNP build progress from an exact incremental checkpoint.
The source archive must already have been verified before using this script."""
import argparse,hashlib,json,pathlib,subprocess,tarfile,tempfile
p=argparse.ArgumentParser()
p.add_argument("archive",type=pathlib.Path)
p.add_argument("--sha256",required=True)
p.add_argument("--source",type=pathlib.Path,default=pathlib.Path(__file__).parent)
p.add_argument("--cache",type=pathlib.Path,default=pathlib.Path("/tmp/pnptotalsat1065"))
a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(a.archive.read_bytes())==a.sha256
a.cache.mkdir(parents=True,exist_ok=True)
frozen=[a.source/"pnp_frozen",a.source/"pnp_frozen_extra1061",a.source/"pnp_frozen_extra1065"]
with tempfile.NamedTemporaryFile(suffix=".tar") as f:
 subprocess.run(["zstd","-q","-d","-f",str(a.archive),"-o",f.name],check=True)
 with tarfile.open(f.name) as t:
  manifest=json.load(t.extractfile("BUILD_CACHE_MANIFEST.json"))
  assert manifest["lean_version"]=="4.26.0"
  entries=manifest.get("pnp_totalsat",[])
  rows={}
  known=a.cache/"CACHE_MANIFEST.tsv"
  if known.exists():
   for line in known.read_text().splitlines():
    if len(line.split("\t"))==4: rows[line.split("\t")[0]]=line
  for e in entries:
   mod=e["module"]
   rel=pathlib.Path(*mod.split(".")).with_suffix(".lean")
   assert rel.parts[0]=="PNP" and all(x not in ("..",".") for x in rel.parts)
   src=next(f/rel for f in frozen if (f/rel).is_file())
   assert sha(src.read_bytes())==e["source_sha256"]
   expected="pnp_totalsat/"+str(rel.with_suffix(".olean"))
   assert e["name"]==expected
   data=t.extractfile(expected).read()
   assert sha(data)==e["olean_sha256"]
   dest=a.cache/rel.with_suffix(".olean");dest.parent.mkdir(parents=True,exist_ok=True)
   dest.write_bytes(data)
   if "log_name" in e:
    log=t.extractfile(e["log_name"]).read();assert sha(log)==e["log_sha256"]
    dest.with_suffix(".log").write_bytes(log)
   rows[mod]="\t".join([mod,e["source_sha256"],e["olean_sha256"],"REBUILT"])
  known.write_text("\n".join(rows[k] for k in sorted(rows))+"\n")
  print("Restored",len(entries),"exact rebuilt original PNP modules; resume with build_pnp_totalsat1065.py.")
