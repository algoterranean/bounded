from pathlib import Path
import hashlib
R=Path("research/atg/continuation")
D=R/"C2649_C2656/L2653"
old=R/"C2641_C2648/L2645/NativeRemaining2645.lean"
s=old.read_text()
# The only old source errors were two untyped outer numerals in new adapter.
# Historical declarations and proof bodies are unmodified.
s=s.replace("Covers StandardNat StandardNat_PA K (2^(2^(a*K+b)+1))","Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))")
s=s.replace("windowEnv StandardNat (2^(2^(a*K+b)+1)) K","windowEnv StandardNat ((2:Nat)^(2^(a*K+b)+1)) K")
p1=R/"C2609_C2616/L2613/Pi1Guard2613.lean"; p2=R/"C2609_C2616/L2613/PurePi12613.lean"; p3=R/"C2617_C2624/L2621/Pi1Exact2621.lean"
a=p1.read_text(); b=p2.read_text(); c=p3.read_text()
s+="\nnamespace ATG.PAResearch.L2613\nopen PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589\nopen Arithmetic (feval)\n"
s+=a[a.index("def allK :"):a.index("theorem allK_eval")]
s+=b[b.index("inductive PureBounded"):b.index("def purePaid")]
s+=b[b.index("def TruePi1Model"):b.index("theorem actual_truePi1_positive")]
s+="\nend ATG.PAResearch.L2613\n"
s+="\nnamespace ATG.PAResearch.L2621\nopen PNP.Meta.PA ATG.PAResearch.L2613\n"
s+=c[c.index("def toPureBounded"):c.index("theorem allK_inner")]
s+="\nend ATG.PAResearch.L2621\n"
s+=(D/"NativeAppend2653.lean.inc").read_text()
(D/"Native2653.lean").write_text(s)
(D/"source-inputs.txt").write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in [old,p1,p2,p3,D/"NativeAppend2653.lean.inc"]))
