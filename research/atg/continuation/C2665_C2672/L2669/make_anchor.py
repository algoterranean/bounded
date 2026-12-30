from pathlib import Path
import hashlib
R=Path("research/atg/continuation")
D=R/"C2665_C2672/L2669"
B=R/"C2601_C2608/L2605"
parts=["namespace ATG.PAResearch.L2605\nopen ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589\ntheorem std_le (x y:Nat):leP StandardNat x y↔x≤y:=by\n  change (∃d:Nat,x+d=y)↔x≤y\n  constructor\n  · rintro ⟨d,rfl⟩;omega\n  · intro h;exact ⟨y-x,by omega⟩\nend ATG.PAResearch.L2605\n"]; hs=[]
def get(name):
    p=B/name; hs.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}")
    return p.read_text()
def body(s):
    return "".join(l for l in s.splitlines(keepends=True) if not l.startswith("import ")).replace(" ATG.PAResearch.L2597","")
for n in ["NativeExec2605.lean","StandardWords2605.lean","NativeEval2605.lean"]:
    parts.append("\n-- EXACT HISTORICAL SOURCE "+n+"\n"+body(get(n)))
s=get("BadExec2605.lean")
parts.append("\nnamespace ATG.PAResearch.L2605\nopen ATG.TwoSorted PaperI.OrdinaryVerifier\n"+s[s.index("def rawBool"):s.index("def rowSizeNat")]+"\nend ATG.PAResearch.L2605\n")
s=get("ActualBad2605.lean")
parts.append("\nnamespace ATG.PAResearch.L2605\nopen PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589\nopen ATG.TwoSorted PaperI.OrdinaryVerifier PaperI.PrefixVerifier PaperI.ActualDecisionSyntax\nlocal notation \"S\"=>StandardNat\nlocal notation \"P\"=>StandardNat_PA\nlocal notation \"M\"=>actual_PA_words S P\n"+s[s.index("theorem raw_bool_exact"):s.index("theorem numeral_std")]+"\n#print axioms raw_bool_exact\n#print axioms sat_bool_exact\nend ATG.PAResearch.L2605\n")
(D/"UnsatAnchor2669.lean").write_text("import NativeConsequences2653\n"+"".join(parts)+(D/"AnchorAppend2669.lean.inc").read_text())
(D/"source-inputs.txt").write_text("\n".join(hs)+"\n")
