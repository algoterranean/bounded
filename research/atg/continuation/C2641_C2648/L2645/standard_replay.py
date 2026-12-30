from pathlib import Path
import hashlib
R=Path("research/atg/continuation")
D=R/"C2641_C2648/L2645"
bodies=[]; hashes={}
def get(p):
    f=R/p; hashes[str(f)]=hashlib.sha256(f.read_bytes()).hexdigest(); return f.read_text()
def slice_(p,a,b,ns,pre):
    s=get(p); bodies.append(f"\n-- EXACT DECLARATIONS FROM {p}\nnamespace {ns}\n"+pre+"\n"+s[s.index(a):s.index(b,s.index(a))]+"\nend "+ns+"\n")
slice_("C2585_C2592/L2589/StandardEscape2589.lean","def StandardNat","theorem standard_named_PeqNP","ATG.PAResearch.L2589","open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525\nopen Arithmetic (feval push)")
slice_("C2577_C2584/L2581/NumericLength2581.lean","theorem power_zero_graph","theorem half_lt_double","ATG.PAResearch.L2581","open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541\nopen Arithmetic (beta)\nvariable (A:Arithmetic) (P:ModelsPA A)\nlocal notation \"C0\" => core_of_literal_PA A P\nlocal notation \"E\" => expanded A C0")
slice_("C2633_C2640/L2637/DenseBarrier2637.lean","theorem power_standard","theorem denseBound_standard","ATG.PAResearch.L2637","open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2581 ATG.PAResearch.L2589")
p="C2617_C2624/L2621/LiteralBounded2621.lean"
s=get(p); bodies.append("\n-- EXACT SOURCE "+p+"\n"+"".join(l for l in s.splitlines(keepends=True) if not l.startswith("import ")))
(D/"StandardDense2645.lean").write_text("import Narrow2645\n"+"".join(bodies)+(D/"StandardAppend2645.lean.inc").read_text())
(D/"standard-inputs.txt").write_text("".join(f"{v}  {k}\n" for k,v in hashes.items()))
