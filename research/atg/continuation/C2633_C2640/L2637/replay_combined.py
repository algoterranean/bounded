from pathlib import Path
import hashlib, sys
ROOT=Path("research/atg/continuation")
HERE=ROOT/"C2633_C2640/L2637"
historical = {
 "C2585_C2592/L2589": "FailureWindows2589 WindowGrowth2589 StandardEscape2589",
 "C2593_C2600/L2597": "Totalization2597 PaidGraph2597 PaidEval2597 GuardedTruth2597",
 "C2609_C2616/L2613": "ArithmeticUltra2613 PAUltra2613 AllGuards2613 Pi1Guard2613 PurePi12613 EscapeExact2613",
 "C2617_C2624/L2621": "SigmaBad2621 BadDelta2621 LeastDelta2621 Pi1Exact2621",
 "C2625_C2632/L2629": "SigmaMajorant2629 TailMajorant2629",
 "C2633_C2640/L2637": "DenseBarrier2637 BareGuard2637"
}
if "--first-pass" in sys.argv:
    historical["C2633_C2640/L2637"]="DenseBarrier2637"
files=[ROOT/d/(m+".lean") for d,mods in historical.items() for m in mods.split()]
names={f.stem for f in files}
imports=set()
bodies=[]
hashes=[]
for f in files:
    s=f.read_text()
    hashes.append(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {f}")
    lines=[]
    for line in s.splitlines(keepends=True):
        if line.startswith("import "):
            for i in line.split()[1:]:
                if i not in names:
                    imports.add(i)
        else:
            lines.append(line)
    bodies.append(f"\n-- EXACT SOURCE: {f}\n"+"".join(lines))
(HERE/"Combined2637.lean").write_text("".join(f"import {i}\n" for i in sorted(imports))+"".join(bodies))
(HERE/"combined-source-inputs.txt").write_text("\n".join(hashes)+"\n")
