from pathlib import Path
import hashlib
R=Path("research/atg/continuation")
D=R/"C2641_C2648/L2645"
# Original dependency order, omitting entire arithmetic modules already
# kernel-checked in Narrow2645 / StandardDense2645.
mods={
"C2513_C2520/L2517":"MarkedPA2517 SubPA2517 FullPA2517 MarkedModel2517 FullModel2517 CanonicalPA2517 LengthModel2517 LengthUnique2517 NamedNativePA2517",
"C2521_C2528/L2525":"PAExpansion2525 PANative2525",
"C2529_C2536/L2533":"NativePA2533 MarkerPA2533 NativeCollection2533 ClockRoster2533",
"C2537_C2544/L2541":"ClockLocal2541 ClockExtract2541 ClipPower2541 NamedPower2541 CapExists2541",
"C2545_C2552/L2549":"HalfShift2549 AppendBit2549 Comprehension2549 ClockPack2549 NamedEquiv2549 AlternativeD2549",
"C2569_C2576/L2573":"BoolScan2573 ScanMeaning2573 BoolGraph2573 BoundedChecker2573 CheckExact2573 NativeChecks2573 RawBound2573",
"C2577_C2584/L2581":"NumericLength2581 RecordBounds2581 TerminalFinite2581 SatScan2581 TerminalScan2581 TerminalTotal2581 BadGraph2581",
"C2585_C2592/L2589":"FirstFailure2589 FailureWindows2589 WindowGrowth2589 StandardEscape2589",
"C2617_C2624/L2621":"SigmaPrimitive2621 SigmaDual2621 SigmaChecker2621 SigmaBad2621 BadDelta2621 DeltaClosure2621 LeastDelta2621"
}
included={m for ms in mods.values() for m in ms.split()}
in_cache=set("ModelPA2517 PAAlgebra2525 PAOrder2525 PADivision2525 PACong2525 PAChinese2525 PABetaCommon2525 PABetaFinal2525 FiniteChoice2533 Power2541 SigmaBase2621 LiteralBounded2621".split())
skip={
"SubPA2517":[("abbrev TS","def lenNum")],
"FullPA2517":[("def liftMap","theorem env_liftMap")],
"MarkedModel2517":[("def oneA","structure Half"),("def equalPrefixD","theorem div_internal_unique")],
"PAExpansion2525":[("noncomputable def expanded (","noncomputable def expanded_half"),("theorem one_le_of_pos","theorem half_succ_le")],
"NativeCollection2533":[("theorem expanded_teval","theorem expanded_envT")],
"HalfShift2549":[("def args3","def divAt")],
"AlternativeD2549":[("def powGraphD","-- Context free")],
"NumericLength2581":[("theorem power_zero_graph","theorem half_lt_double")],
"StandardEscape2589":[("def StandardNat","theorem standard_named_PeqNP")],
"SigmaPrimitive2621":[("def sbEq","def sigma_half"),("def sigma_powGraph","def sigma_term")],
}
imports={"PureGuard2645"}; bodies=[]; hashes=[]
for d,ms in mods.items():
    for m in ms.split():
        p=R/d/(m+".lean"); raw=p.read_text(); hashes.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p}")
        for l in raw.splitlines():
            if l.startswith("import "):
                imports.update(i for i in l.split()[1:] if i not in included and i not in in_cache)
        for a,b in skip.get(m,[]):
            x=raw.index(a); y=raw.index(b,x); raw=raw[:x]+raw[y:]
        raw="".join(l for l in raw.splitlines(keepends=True) if not l.startswith("import "))
        bodies.append(f"\n-- EXACT SOURCE EXCEPT DECLARATIONS ALREADY CHECKED: {p}\n"+raw)
(D/"NativeRemaining2645.lean").write_text("".join(f"import {i}\n" for i in sorted(imports))+"".join(bodies)+(D/"NativeAppend2645.lean.inc").read_text())
(D/"native-inputs.txt").write_text("\n".join(hashes)+"\n")
