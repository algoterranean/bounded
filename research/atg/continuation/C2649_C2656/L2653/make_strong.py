from pathlib import Path
import hashlib
R=Path("research/atg/continuation")
D=R/"C2649_C2656/L2653"
mods={
"C2593_C2600/L2597":"Totalization2597 PaidGraph2597 PaidEval2597 GuardedTruth2597",
"C2609_C2616/L2613":"ArithmeticUltra2613 PAUltra2613 AllGuards2613 Pi1Guard2613 PurePi12613 EscapeExact2613",
"C2617_C2624/L2621":"Pi1Exact2621",
"C2625_C2632/L2629":"SigmaMajorant2629 TailMajorant2629"}
included={m for ms in mods.values() for m in ms.split()}
imports={"Native2653"}; bodies=[]; hashes=[]
for d,ms in mods.items():
    for m in ms.split():
        p=R/d/(m+".lean"); raw=p.read_text(); hashes.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}")
        for l in raw.splitlines():
            if l.startswith("import "):
                imports.update(i for i in l.split()[1:] if i not in included and i.startswith("Mathlib."))
        skip={
           "Pi1Guard2613":[("def allK :","theorem allK_eval")],
           "PurePi12613":[("inductive PureBounded","def purePaid"),("def TruePi1Model","theorem actual_truePi1_positive")],
           "Pi1Exact2621":[("def toPureBounded","theorem allK_inner")]}
        for a,b in skip.get(m,[]):
            x=raw.index(a);y=raw.index(b,x);raw=raw[:x]+raw[y:]
        if m=="SigmaMajorant2629":
            # Original prospective proof needs the same explicit negation
            # reduction as verified PureGuard2645.failedGraph_exact.
            raw=raw.replace("simp only [Arithmetic.dand_eval, Arithmetic.substF_eval,windowTail_eval]", "simp only [Arithmetic.dand_eval, Arithmetic.feval, Arithmetic.substF_eval,windowTail_eval]")
        raw="".join(l for l in raw.splitlines(keepends=True) if not l.startswith("import "))
        bodies.append(f"\n-- HISTORICAL SOURCE: {p}\n"+raw)
(D/"StrongMajorant2653.lean").write_text("".join(f"import {i}\n" for i in sorted(imports))+"".join(bodies))
(D/"strong-inputs.txt").write_text("\n".join(hashes)+"\n")
