import PaperIMFVSourceLabelFormula

/-! Actual bounded comprehension acquires the entire source gate-label
field. Padding trim is harmless and reconstructed by assembleProg. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.BoundedSelectorEval
open ATG.CoordinateResourcePrograms (Value numEnv strEnv getNS getSS)
open ATG.CanonicalStrings ATG.NonstandardStrings PaperI.HardNative
noncomputable section
set_option maxHeartbeats 1800000

theorem sourceLabelEnv_eq (v a t g P : Nat) :
    sourceLabelEnv v a t g P=
    push v (numEnv (Value.nums [a,t,g,P])) := by
  funext i
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  simp [sourceLabelEnv,push,numEnv,getNS]

-- The source formula only accesses free numbers 0,...,4. It is useful
-- to use a total environment which agrees beyond these as well.
theorem sourceLabelProg_run (G : AdviceSeed) (q : Nat) (a t g P : AProgram)
    (i h : Nat) (X : Bits) (ha:nr G a i=2^(3*h+nr G g i))
    (hP:nr G P i=2^(nr G g i)) :
    sr G (sourceLabelProg q a t g P) i=
      trim (heapLabels (mfvHost q X (nr G t i) h (nr G g i))) := by
  let A:=nr G a i
  let t':=nr G t i
  let g':=nr G g i
  let P':=nr G P i
  change trim (comp (sourceLabelBody q) (numEnv (Value.nums [A,t',g',P'])) (strEnv (Value.strs [])) A)=_
  apply canon_ext (trim_canon _) (trim_canon _)
  intro v
  rw [trim_bit,trim_bit]
  by_cases hv:v<A
  · change raw.bit v (comp (sourceLabelBody q) (numEnv (Value.nums [A,t',g',P'])) (strEnv (Value.strs [])) A)↔_
    rw [comp_bit _ _ _ _ _ hv]
    have hb : Eval raw (push v (numEnv (Value.nums [A,t',g',P']))) (strEnv (Value.strs [])) (sourceLabelBody q) ↔
        v<A∧sourceGateTest q t' g' v := by
      have he:sourceLabelEnv v A t' g' (2^g')=push v (numEnv (Value.nums [A,t',g',P'])) := by
        rw [←show P'=2^g' from hP]
        exact sourceLabelEnv_eq _ _ _ _ _
      rw [←he]
      exact sourceLabelBody_standard q v A t' g' _
    rw [hb]
    have ha':v<2^(3*h+g') := by simpa [A,g',ha] using hv
    rw [sourceGateTest_exact q X t' h g' v ha']
    have hv':v<2^(3*h+nr G g i) := hv.trans_eq ha
    simp [heapLabels,rawBit,hv',t',g',hv]
  · have hl: (comp (sourceLabelBody q) (numEnv (Value.nums [A,t',g',P'])) (strEnv (Value.strs [])) A).length=A :=
      comp_length _ _ _ _
    exact ⟨fun h=>(hv (hl ▸ rawBit_lt h)).elim,fun h=> (hv (by simpa [heapLabels,A,g',ha] using rawBit_lt h)).elim⟩

#print axioms sourceLabelEnv_eq
#print axioms sourceLabelProg_run
end
end PaperI.MFV
