#!/usr/bin/env python3
"""Snapshot ONLY completed, hash-verified local Lean objects and receipts.

This private build cache is not a formalization result; source and Lean logs
remain separately versioned. It can resume the same frozen-source build
after executor loss. No object from an unverified upstream project is used.
"""
from pathlib import Path
import argparse,hashlib,io,json,tarfile

def digest(p):
    h=hashlib.sha256()
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""): h.update(b)
    return h.hexdigest()

def include(run,tar):
    records=[]
    receipt=run/"replay.jsonl"
    if not receipt.is_file(): return 0
    for l in receipt.read_text().splitlines():
        try: q=json.loads(l)
        except json.JSONDecodeError: continue
        if q.get("pass") is not True: continue
        obj=run/"olean"/(q["name"].replace(".","/")+".olean")
        log=run/q["log"]
        if not obj.is_file() or not log.is_file() or digest(obj)!=q["olean_sha256"]: continue
        txt=log.read_text(errors="replace")
        if "sorryAx" in txt or "declaration uses 'sorry'" in txt or "error:" in txt: continue
        records.append(q)
        for f in (obj,log):
            tar.add(f,arcname=str(Path(run.name)/f.relative_to(run)),recursive=False)
    data="".join(json.dumps(q)+"\n" for q in records).encode()
    i=tarfile.TarInfo(str(Path(run.name)/"replay.jsonl"));i.size=len(data)
    tar.addfile(i,io.BytesIO(data))
    return len(records)

if __name__=="__main__":
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("output",type=Path)
    a.add_argument("runs",type=Path,nargs="+")
    ns=a.parse_args()
    with tarfile.open(ns.output,"w:gz",compresslevel=3) as tf:
        for run in ns.runs:
            print(run,include(run,tf),"verified receipts")
