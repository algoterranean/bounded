#!/usr/bin/env python3
"""Resume a local source-only replay under the frozen Cycle 1093 manifest.

Only objects accompanied by receipts from this same verified source build,
with exact source hash, exact olean hash and clean axiom log, are retained.
Dependency closure is checked before reusing any cached object. The ordinary
portable replay remains the independent no-cached-object rebuild path.
"""
import argparse, importlib.util, json, os, re, subprocess, sys, time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

root = Path(__file__).resolve().parents[5]
assert (root / "replay-portable1093.py").is_file(), root
spec = importlib.util.spec_from_file_location("frozen_replay", root / "replay-portable1093.py")
r = importlib.util.module_from_spec(spec)
sys.modules["frozen_replay"] = r
spec.loader.exec_module(r)

TARGETS = [
    "BinaryPVInheritedInduction",
    "PaperIHardProperUnion",
    "PaperIOrdinaryPrimeStages",
    "PaperIIOrdinaryTV0Independence1070",
    "PaperIIBinarySATFinal1071",
    "PaperIIBinarySourceTerms1071",
]
def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--run", type=Path, default=root/".replication/seven-2417")
    a.add_argument("--jobs", type=int, default=5)
    a.add_argument("--module", action="append", default=[])
    a.add_argument("--verify-only", action="store_true")
    ns=a.parse_args()
    targets=ns.module or TARGETS
    modules,_=r.inventory(root)
    needed=r.select_closure(modules,targets)
    env=dict(os.environ)
    env.pop("LEAN_PATH",None); env.pop("LEAN_SRC_PATH",None)
    r.check_lean(root,env)
    run=ns.run.resolve()
    run.mkdir(parents=True,exist_ok=True)
    obj=run/"olean"; logs=run/"logs"
    obj.mkdir(exist_ok=True); logs.mkdir(exist_ok=True)
    receipt=run/"replay.jsonl"
    existing={}
    if receipt.exists():
        for line in receipt.read_text().splitlines():
            try:
                q=json.loads(line)
            except json.JSONDecodeError:
                continue
            n=q["name"]
            if n in needed and q.get("pass") is True:
                existing[n]=q

    def valid(n):
        q=existing[n]
        p=obj/r.module_path(n,".olean")
        lg=run/q["log"]
        if not (p.is_file() and lg.is_file() and
                q.get("source_sha256")==modules[n].digest and
                q.get("olean_sha256")==r.sha(p) and
                r.sha(modules[n].source)==modules[n].digest):
            return False
        t=lg.read_text(errors="replace")
        bad=set()
        for record in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", t):
            bad |= {x.strip() for x in record.split(",")} - r.ALLOWED_AXIOMS
        return not bad and "sorryAx" not in t and "declaration uses 'sorry'" not in t and "error:" not in t

    verified={n for n in existing if valid(n)}
    # Reject a receipt whose transitive local inputs cannot be reused.
    done=set()
    while True:
        ready={n for n in verified-done if modules[n].deps <= done}
        if not ready: break
        done |= ready
    print(f"Verified reusable local source receipts {len(done)}/{len(needed)}.",flush=True)
    if ns.verify_only: return
    mathlib=root/".replication/mathlib4"
    mathmods={e for n in needed for e in modules[n].external if e=="Mathlib" or e.startswith("Mathlib.")}
    lean_path=r.setup_mathlib(mathlib,root,env,mathmods,False,run) if mathmods else ""
    cmd_env=dict(env, LEAN_PATH=os.pathsep.join(x for x in [str(obj),lean_path] if x))
    # Prioritize the small syntax base, then I1 sources, then the binary endpoint.
    tier={}
    for ix,t in enumerate(targets):
        for n in r.select_closure(modules,[t]):
            tier.setdefault(n,ix)
    pending=needed-done
    active={}
    def build(n):
        m=modules[n]
        r.exact(m.source,m.digest)
        p=obj/r.module_path(n,".olean")
        lg=logs/r.module_path(n,".log")
        p.parent.mkdir(parents=True,exist_ok=True);lg.parent.mkdir(parents=True,exist_ok=True)
        with lg.open("w") as f:
            proc=subprocess.run(["lean","--tstack=65536",f"--root={m.root}","-o",str(p),str(m.source)],cwd=root if m.pnp else mathlib,env=cmd_env,stdout=f,stderr=subprocess.STDOUT)
        t=lg.read_text(errors="replace")
        bad=set()
        for record in re.findall(r"depends on axioms:\s*\[([^\]]*)\]",t):
            bad |= {x.strip() for x in record.split(",")} - r.ALLOWED_AXIOMS
        ok=proc.returncode==0 and p.is_file() and r.sha(m.source)==m.digest and not bad and "sorryAx" not in t and "declaration uses 'sorry'" not in t and "error:" not in t
        return {"name":n,"pass":ok,"source_sha256":m.digest,
                "olean_sha256":r.sha(p) if ok else None,"log":str(lg.relative_to(run)),
                "bad_printed_axioms": sorted(bad),"returncode":proc.returncode}
    started=time.monotonic()
    with receipt.open("a",encoding="utf-8") as f, ThreadPoolExecutor(max_workers=ns.jobs) as pool:
        while pending or active:
            ready=sorted((n for n in pending if modules[n].deps <= done),key=lambda n:(tier[n],n))
            for n in ready[:ns.jobs-len(active)]:
                pending.remove(n);active[pool.submit(build,n)]=n
            r.require(bool(active),"unresolved verified closure")
            completed,_=wait(active, return_when=FIRST_COMPLETED)
            for future in completed:
                n=active.pop(future)
                q=future.result()
                f.write(json.dumps(q)+"\n");f.flush()
                r.require(q["pass"],f"Replay failed {n}; {q['log']}")
                done.add(n)
                print(f"PASS {len(done)}/{len(needed)} {n}",flush=True)
    print(f"Complete verified closure: {len(done)} modules, {time.monotonic()-started:.0f}s this resumed run",flush=True)

if __name__=="__main__":
    main()
