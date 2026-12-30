from pathlib import Path
import hashlib
R=Path("research/atg/continuation")
D=R/"C2641_C2648/L2645"
bodies=[]; h={}
def read(path):
    p=R/path
    h[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
    return p.read_text()
def emit(path,body):
    bodies.append(f"\n-- EXACT DECLARATIONS FROM {path}\n"+body.rstrip()+"\n")
def whole(path):
    s=read(path)
    emit(path,"".join(l for l in s.splitlines(keepends=True) if not l.startswith("import ")))
def slice_(path,start,end,namespace="ATG.PAResearch.L2517",opening="open PNP.Meta.PA",extra=""):
    s=read(path)
    b=s[s.index(start):s.index(end,s.index(start))]
    emit(path,"namespace "+namespace+"\n"+opening+"\n"+extra+"\n"+b+"\nend "+namespace)
A="C2513_C2520/L2517/"
P="C2521_C2528/L2525/"
V="C2529_C2536/L2533/"
W="C2537_C2544/L2541/"
X="C2545_C2552/L2549/"
S="C2617_C2624/L2621/"
slice_(A+"SubPA2517.lean","abbrev TS","def lenNum")
slice_(A+"FullPA2517.lean","def liftMap","theorem env_liftMap")
whole(A+"ModelPA2517.lean")
slice_(A+"MarkedModel2517.lean","def oneA","structure Half",extra="variable (A : Arithmetic)")
slice_(A+"MarkedModel2517.lean","def equalPrefixD","theorem div_internal_unique",opening="open PNP.Meta.PA Arithmetic",extra="variable (A : Arithmetic)")
for n in ["PAAlgebra","PAOrder","PADivision"]: whole(P+n+"2525.lean")
s=read(P+"PAExpansion2525.lean")
b=s[s.index("namespace ATG.PAResearch.L2525"):s.index("noncomputable def expanded_half")]
extra=s[s.index("theorem one_le_of_pos"):s.index("theorem add_one")]+s[s.index("theorem add_one"):s.index("\ntheorem ",s.index("theorem add_one")+1)]
emit(P+"PAExpansion2525.lean",b+"\n"+extra+"\nend ATG.PAResearch.L2525")
for n in ["PACong","PAChinese","PABetaCommon","PABetaFinal"]: whole(P+n+"2525.lean")
whole(V+"FiniteChoice2533.lean")
whole(W+"Power2541.lean")
slice_(X+"HalfShift2549.lean","def args3","def divAt",namespace="ATG.PAResearch.L2549",opening="open PNP.Meta.PA ATG.PAResearch.L2517")
slice_(V+"NativeCollection2533.lean","theorem expanded_teval","theorem expanded_envT",namespace="ATG.PAResearch.L2533",opening="open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525",extra='variable (A:Arithmetic) (P:ModelsPA A)\nlocal notation "C" => core_of_literal_PA A P\nlocal notation "E" => expanded A C')
slice_(X+"AlternativeD2549.lean","def powGraphD","-- Context free",namespace="ATG.PAResearch.L2549",opening="open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541\nopen Arithmetic (feval beta)",extra='variable (A:Arithmetic) (P:ModelsPA A)\nlocal notation "C0" => core_of_literal_PA A P\nlocal notation "E" => expanded A C0\nlocal notation "H" => expanded_base A C0')
whole(S+"SigmaBase2621.lean")
slice_(S+"SigmaPrimitive2621.lean","def sbEq","def sigma_half",namespace="ATG.PAResearch.L2621",opening="open PNP.Meta.PA ATG.PAResearch.L2517")
slice_(S+"SigmaPrimitive2621.lean","def sigma_powGraph","def sigma_term",namespace="ATG.PAResearch.L2621",opening="open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2549")
whole("C2633_C2640/L2637/DenseBoundCore2637.lean")
(D/"Narrow2645.lean").write_text("import PNP.Meta.PACourse\n"+"".join(bodies)+"""
#print axioms ATG.PAResearch.L2525.expanded_beta
#print axioms ATG.PAResearch.L2549.powAt_eval
#print axioms ATG.PAResearch.L2621.sigma_powAt
#print axioms ATG.PAResearch.L2637Core.denseGraphSigma
#print axioms ATG.PAResearch.L2637Core.denseGraph_eval
#print axioms ATG.PAResearch.L2637Core.denseGraph_total
""")
(D/"source-inputs.txt").write_text("".join(f"{v}  {k}\n" for k,v in h.items()))
