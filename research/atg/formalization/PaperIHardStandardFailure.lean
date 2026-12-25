import PaperIHardStandardProjection
import PaperIInvalidSearchFinal

namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.VirtualWordSyntax PaperI.InvalidSearchTrace
noncomputable section
set_option maxHeartbeats 2000000

theorem standard_legal_projected_failure (d : Nat) (E f w : Bits) (C : Code) (cs : List Config)
    (hp:parseMarked .search E=some C) (hv:verify (mark f) (mark w)=true)
    (hc:checkRows .search (some C) f ((f.length+2)^d) cs=true)
    (hf:let c:=cs.getD ((f.length+2)^d) (initial .search (some C) ((f.length+2)^d))
        ¬(c.state=C.q∧verify (mark f) (mark c.output)=true)) :
    let T:=(f.length+2)^d
    let c:=cs.getD T (initial .search (some C) T)
    let Z:=standardPacked C f T cs
    Eval listModel (lowerNums listModel C.q (width C.q) f.length T c.output.length w.length)
      (lowerPhysical listModel E Z (pairEncode f w)) (lowerProjectedBody d) := by
  let T:=(f.length+2)^d
  let c:=cs.getD T (initial .search (some C) T)
  let Z:=standardPacked C f T cs
  obtain ⟨hl,hs,hb,ho⟩:=standardPacked_final E f C T cs hp hc
  have ht : Eval listModel (dynamicEnv C.q (width C.q) f.length T) (traceStrings E Z (mark f)) (validNativeTraceFormula .search) :=
    (valid_native_formula_exact hp).mpr (checked_packed_roundtrip_valid hp hc)
  have hm := standard_matrix_with_trace (validNativeTraceFormula .search) d C.q (width C.q) E Z f w c.output hv ht hl hb ho
    (fun h=>hf ⟨hs.mp h.1,h.2⟩)
  exact standard_virtual_matrix (hardLowerRecord d) (hardLowerRecord_noeq d) C.q (width C.q) T E Z f w c.output ho hm

theorem standard_invalid_projected_failure (d : Nat) (E f w : Bits)
    (hp:parseMarked .search E=none) (hv:verify (mark f) (mark w)=true) :
    ∃ Z, Eval listModel (lowerNums listModel (traceQ E) (width (traceQ E)) f.length ((f.length+2)^d) (0:Nat) w.length)
      (lowerPhysical listModel E Z (pairEncode f w)) (virtFormula lowerView 0 (invalidLowerRecord d)) := by
  let T:=(f.length+2)^d
  let q:=traceQ E
  obtain ⟨Z,hZ⟩:=invalidNativeTrace_exists (F:=f) hp T
  obtain ⟨hs,hl⟩:=invalidNativeTrace_final hZ
  have ho : ∀ i<([]:Bits).length,Z.getD (finalOutBit q (width q) f.length T i) false=([]:Bits).getD i false := by simp
  have hm:=standard_matrix_with_trace invalidNativeTraceFormula d q (width q) E Z f w [] hv hZ (Nat.zero_le _) hl ho
    (fun h=>hs h.1)
  exact ⟨Z,standard_virtual_matrix (invalidLowerRecord d) (invalidLower_noeq d) q (width q) T E Z f w [] ho hm⟩

#print axioms standard_legal_projected_failure
#print axioms standard_invalid_projected_failure
end
end PaperI.HardNative
