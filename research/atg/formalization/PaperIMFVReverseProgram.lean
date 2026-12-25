import PaperIMFVReverseFormula
import PaperIMFVGuardedReverse

/-! Actual guarded bounded comprehension of every reverse evaluation
bit. Its source is the already represented input prefix array, and the
literal output is the genuine full heap evaluation. -/
namespace PaperI.MFV
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.BoundedSelectorEval
open ATG.GuardedAdviceModClosure ATG.NonstandardArithmetic ATG.CanonicalStrings
open ATG.CoordinateResourcePrograms (Value numEnv strEnv getNS getSS)
open ATG.NonstandardStrings PaperI.HardNative Filter
open ATGPaperIIITrace ATGPaperIIIModSyntax
noncomputable section
set_option maxHeartbeats 2500000

def reverseProg (q : Nat) (a t h g P Z : AProgram) : AProgram :=
  .comp (reverseBody q) (.consN a (.consN t (.consN h (.consN g (.consN P .nilN))))) (.consS Z .nilS)
    (.mul (numeralProg 2) a)

theorem reverseEnv_eq (v a t h g P : Nat) :
    reverseEnv v a t h g P=push v (numEnv (Value.nums [a,t,h,g,P])) := by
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
  simp [reverseEnv,push,numEnv,getNS]

theorem reverseProg_run (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3)
    (a t h g P Z : AProgram) (i : Nat) (X : Bits)
    (ha:nr G a i=2^(3*nr G h i+nr G g i)) (hP:nr G P i=2^(nr G g i))
    (hg:(nr G t i+1)*q<2^(nr G g i)) (hm:ModLocal q (nr G t i) X (sr G Z i)) :
    sr G (reverseProg q a t h g P Z) i=heapArray (mfvHost q X (nr G t i) (nr G h i) (nr G g i)) := by
  let A:=nr G a i
  let t':=nr G t i
  let h':=nr G h i
  let g':=nr G g i
  let P':=nr G P i
  let W:=sr G Z i
  change trim (comp (reverseBody q) (numEnv (Value.nums [A,t',h',g',P'])) (strEnv (Value.strs [W])) (nr G (numeralProg 2) i*A))=_
  rw [numeralProg_run]
  unfold heapArray
  apply canon_ext (trim_canon _) (trim_canon _)
  intro v
  rw [trim_bit,trim_bit]
  by_cases hv:v<2*A
  · change raw.bit v (comp (reverseBody q) (numEnv (Value.nums [A,t',h',g',P'])) (strEnv (Value.strs [W])) (2*A))↔_
    rw [comp_bit _ _ _ _ _ hv]
    have hb:Eval raw (push v (numEnv (Value.nums [A,t',h',g',P']))) (strEnv (Value.strs [W])) (reverseBody q) ↔
        v<2*A∧reverseValue q W t' h' g' v=true := by
      rw [←reverseEnv_eq v A t' h' g' P']
      have ha':A=2^(3*h'+g') := ha
      have hP':P'=2^g' := hP
      rw [ha',hP']
      exact reverseBody_exact q v t' h' g' hq (strEnv (Value.strs [W]))
    rw [hb]
    have hv':v<2*2^(3*nr G h i+nr G g i) := by rw [←ha];exact hv
    rw [reverseValue_exact q hq t' X W hm h' g' v hg hv']
    simp [ATG.NonstandardStrings.rawBit,hv',t',h',g',hv]
  · have hl:(comp (reverseBody q) (numEnv (Value.nums [A,t',h',g',P'])) (strEnv (Value.strs [W])) (2*A)).length=2*A := comp_length _ _ _ _
    exact ⟨fun h=>(hv (hl ▸ rawBit_lt h)).elim,fun h=> (hv (by simpa [A,h',g',ha] using rawBit_lt h)).elim⟩

def namedReverseProg (q : Nat) (t Z : AProgram) : AProgram :=
  reverseProg q (leafCountProg q t) t (sourceHeightProg t) (hostHeightProg q t) (hostPowerProg q t) Z

theorem namedReverseProg_run (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3) (t Z : AProgram) (i : Nat) (X : Bits)
    (hm:ModLocal q (nr G t i) X (sr G Z i)) :
    sr G (namedReverseProg q t Z) i=reverseHeapArray q (sr G Z i) (nr G t i)
      (bitlen (nr G t i-1)) (bitlen ((nr G t i+1)*q)) := by
  rw [reverseHeapArray_exact q hq _ X _ hm]
  unfold namedReverseProg
  rw [reverseProg_run G q hq _ _ _ _ _ _ i X]
  · rw [sourceHeightProg_run,hostHeightProg_run]
  · rw [leafCountProg_run,sourceHeightProg_run,hostHeightProg_run]
  · rw [hostPowerProg_run,hostHeightProg_run]
  · rw [hostHeightProg_run];exact (bitlen_size _).1
  · exact hm

theorem actual_prefix_implies_named_mfv (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3) (t : (hull G).Num) :
    MPrefix G q t→PosMFV (hull G) (namedStr G (sourceFor G q t)) := by
  rintro ⟨Z,hZ⟩
  let Za:=sName G Z
  let W:=namedReverseProg q (nName G t) Za
  refine ⟨namedStr G W,(named_mfv_positive_los G (sourceFor G q t) W).mpr ?_⟩
  have hl:=(prefix_los G q (by omega) t Z).mp hZ
  apply hl.mono
  intro i hi
  rw [sourceFor,namedSourceProg_run G q hq _ .input i]
  have hh:=namedReverseProg_run G q hq (nName G t) Za i (trim (G.input i)) hi
  rw [show sr G W i=sr G (namedReverseProg q (nName G t) Za) i from rfl,hh]
  obtain ⟨hE,hRoot⟩:=reverseHeapArray_positive q hq (nr G (nName G t) i)
    (trim (G.input i)) (sr G Za i) hi (bitlen (nr G (nName G t) i-1)) (bitlen ((nr G (nName G t) i+1)*q)) (bitlen_size _).1
  exact ⟨(mfvEval_standard _ _ _).mpr ⟨_,hE⟩,hRoot⟩

theorem actual_named_mfv_iff_prefix (G : AdviceSeed) (q : Nat) (hq:q=2∨q=3) (t : (hull G).Num) :
    PosMFV (hull G) (namedStr G (sourceFor G q t))↔MPrefix G q t :=
  ⟨actual_named_mfv_implies_prefix G q hq t,actual_prefix_implies_named_mfv G q hq t⟩

#print axioms reverseEnv_eq
#print axioms reverseProg_run
#print axioms namedReverseProg_run
#print axioms actual_prefix_implies_named_mfv
#print axioms actual_named_mfv_iff_prefix
end
end PaperI.MFV
