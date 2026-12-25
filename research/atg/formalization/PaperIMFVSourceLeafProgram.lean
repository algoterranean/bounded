import PaperIMFVSourceLeafFormula

/-! Actual represented source leaf field followed by actual physical
assembly, all polynomial bounds given by the named dyadic parameters. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.BoundedSelectorEval
open ATG.CoordinateResourcePrograms (Value numEnv strEnv getNS getSS)
open ATG.CanonicalStrings ATG.NonstandardStrings PaperI.HardNative
open ATGPaperIIITrace
noncomputable section
set_option maxHeartbeats 2500000

def sourceLeavesProg (q : Nat) (a t h P N X : AProgram) : AProgram :=
  .comp (sourceLeafBody q) (.consN a (.consN t (.consN h (.consN P (.consN N .nilN))))) (.consS X .nilS) a

theorem sourceLeafEnv_eq (x a t h P N : Nat) :
    sourceLeafEnv x a t h P N=push x (numEnv (Value.nums [a,t,h,P,N])) := by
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
  rcases i with _|i
  · rfl
  simp [sourceLeafEnv,push,numEnv,getNS]

theorem sourceLeavesProg_run (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3)
    (a t h P N X : AProgram) (i g : Nat) (ha:nr G a i=2^(3*nr G h i+g))
    (hP:nr G P i=2^g) (hN:nr G N i=2^(nr G h i)) :
    sr G (sourceLeavesProg q a t h P N X) i=
      trim (heapLeaves (mfvHost q (sr G X i) (nr G t i) (nr G h i) g)) := by
  let A:=nr G a i
  let t':=nr G t i
  let h':=nr G h i
  let P':=nr G P i
  let N':=nr G N i
  let W:=sr G X i
  change trim (comp (sourceLeafBody q) (numEnv (Value.nums [A,t',h',P',N'])) (strEnv (Value.strs [W])) A)=_
  apply canon_ext (trim_canon _) (trim_canon _)
  intro v
  rw [trim_bit,trim_bit]
  by_cases hv:v<A
  · change raw.bit v (comp (sourceLeafBody q) (numEnv (Value.nums [A,t',h',P',N'])) (strEnv (Value.strs [W])) A)↔_
    rw [comp_bit _ _ _ _ _ hv]
    have hb : Eval raw (push v (numEnv (Value.nums [A,t',h',P',N']))) (strEnv (Value.strs [W])) (sourceLeafBody q) ↔
        v<A∧sourceLeafTest q W t' h' g (A+v) := by
      rw [←sourceLeafEnv_eq v A t' h' P' N']
      have ha':A=2^(3*h'+g) := ha
      have hP':P'=2^g := hP
      have hN':N'=2^h' := hN
      rw [ha',hP',hN']
      exact sourceLeafBody_exact q v t' h' g hq (strEnv (Value.strs [W]))
    rw [hb]
    have hv':v<2^(3*nr G h i+g) := hv.trans_eq ha
    have ha':A=2^(3*h'+g) := ha
    rw [ha',sourceLeafTest_exact _ _ _ _ _ _ (by omega) (by rw [pow_succ];omega)]
    simp [heapLeaves,ATG.NonstandardStrings.rawBit,hv',t',h',W,ha']
  · have hl: (comp (sourceLeafBody q) (numEnv (Value.nums [A,t',h',P',N'])) (strEnv (Value.strs [W])) A).length=A :=
      comp_length _ _ _ _
    exact ⟨fun h=>(hv (hl ▸ rawBit_lt h)).elim,fun h=> (hv (by simpa [heapLeaves,A,h',ha] using rawBit_lt h)).elim⟩

#print axioms sourceLeafEnv_eq
#print axioms sourceLeavesProg_run
end
end PaperI.MFV
