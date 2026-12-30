import WordQueryReconstruction
import PaperIIReverseActual1069
import PaperIIPCMPermitTableAlgebra
import PaperIIPCMParamTable
import PaperIIPCMConditionalWord
import PaperIIPCMFlattenFull
import PaperIIProducerPower
import PaperIIPCMIdentity

/-! Use an actual standard polynomial-time Boolean machine as a native BRep.
Use its presence/value predicates to reconstruct an ordinary FP word output
with one actual bounded native table scan. This avoids any appeal to the
target arithmetic model, or to runtime from output-size alone. -/
set_option maxHeartbeats 1500000
namespace ATG.PaperII.ConventionalWordBridge2437
open PaperI.Native PCMKernelClosure PCMClocked PCMEnum Loader FairProducer
open ReverseClock1069 ReverseActual1069 ConventionalNativeController
open PNP.Complexity PNP.TM
open PCMPermitTableAlgebra
open WordQueryReconstruction2437
noncomputable section

/-- The generic version of the old SAT-specialized reverse clock.
Input, initialization, standard transitions, native elapsed time, and
native final acceptance are the SAME ones used in Paper II. -/
theorem conventional_decider_BRep (f : Word → Bool)
    (hf : inP (fun x => f x = true)) : BRep f := by
  obtain ⟨n,M,hdec,p,hp⟩ := hf
  let A := PCMDecisionFull.code (spec M)
  have hA : Legal .decision A := PCMDecisionFull.code_legal _
  obtain ⟨d,hd,hbound⟩ := poly_power (overhead p 3 0)
  let r : Routine := ⟨markedCode .decision A,List.replicate (d-1) false⟩
  have hr : r.degree = d := by
    simp [r,Routine.degree]
    omega
  refine ⟨r,?_⟩
  intro F
  let k := PNP.Complexity.Polynomial.eval p F.length
  let T := (F.length+2)^d
  obtain ⟨h,hh⟩ := hp F
  have hB : 3*(F.length+k+1)+0 ≤ T := by
    simpa only [overhead_exact,k,T] using hbound F.length
  have hstop := actual_physicalClock M F k T h hh hB
  have hge : A.q ≤
      (iterate (step .decision (some A) F) (initial .decision (some A) T)
        (3*(F.length+k+1)+0)).state := by rw [hstop]; exact stop_ge _ _
  have hfinal : (iterate (step .decision (some A) F)
        (initial .decision (some A) T) T).state = stopState A h :=
      (CanonicalTimeNative.terminal_later .decision A F _ _ T hB hge).trans hstop
  have hpar : parseMarked .decision (markedCode .decision A) = some A :=
    serialize_exact _ _ hA
  have hlast : decisionValue r (mark F) =
      decide (stopState A h = A.q) := by
    unfold decisionValue
    rw [hr]
    change (match actualLast .decision (markedCode .decision A) (mark F) d with
      | none => false
      | some (C,z) => z.state == C.q) = _
    unfold actualLast
    simp only [hpar,unmark_mark,Bind.bind,Option.bind]
    rw [←iterate_chain,hfinal]
    simp
  apply Bool.eq_iff_iff.mpr
  rw [hlast,decide_eq_true_eq]
  have hacc : (f F = true ↔ h = .accept) :=
    ((hdec F).2).symm.trans (accepted_at_halt M F k h hh)
  cases h <;> simp_all [stopState]

/-- The two bit queries use the actual raw unary-index/parameter pairing
    consumed by the native table. Defined on ALL raw words. -/
def presentQuery (f : Word → Word) (w : Word) : Bool :=
  present (f (right w)) (left w).length

def valueQuery (f : Word → Word) (w : Word) : Bool :=
  value (f (right w)) (left w).length

def wordRow (f : Word → Word) (w : Word) : Word :=
  if presentQuery f w then [valueQuery f w] else []

def reconstructNative (f : Word → Word) (d : Nat) (w : Word) : Word :=
  PCMFlattenFull.flatten
    (tableOf (wordRow f) (fun X => List.replicate ((X.length+2)^d) true) id w)

/-- Exact full physical word production, once the two ordinary P queries
    have actual conventional decision machines. No native WRep premise. -/
theorem conventional_queries_WRep (f : Word → Word) (d : Nat)
    (hbound : ∀ x, (f x).length ≤ (x.length+2)^d+1)
    (hP : inP (fun w => presentQuery f w = true))
    (hB : inP (fun w => valueQuery f w = true)) :
    WRep f := by
  have hp := conventional_decider_BRep _ hP
  have hb := conventional_decider_BRep _ hB
  have hrow : WRep (wordRow f) :=
    PCMConditionalWord.gate_rep _ _ hp (PCMBoolWordFull.boolWord _ hb)
  have hTable : PTable := by
    intro P hP
    exact PCMParamTable.table _ hP
  have hgen : WRep (reconstructNative f d) :=
    PCMWordCompFull.wordComp _ _ PCMFlattenFull.flatten_rep
      (tableOf_rep hTable _ _ _ hrow (ProducerPower.power_rep d) PCMIdentity.identity_rep)
  have he : reconstructNative f d = f := by
    funext w
    rw [reconstructNative,tableOf_exact,PCMFlattenFull.flatten_encoded]
    simp only [wordRow,presentQuery,valueQuery,left_pair,right_pair,id_eq,
      List.length_replicate]
    exact reconstruct_exact _ _ (hbound w)
  rwa [he] at hgen

/-- This is exactly a conventional bit-graph characterization of a
    polynomial-output word map, rather than a custom native algorithm
    assumption. In particular it does not mention a Cook or model target. -/
theorem conventional_output_WRep (f : Word → Word) (p : Polynomial)
    (hsize : ∀ x, (f x).length ≤ PNP.Complexity.Polynomial.eval p x.length)
    (hP : inP (fun w => presentQuery f w = true))
    (hB : inP (fun w => valueQuery f w = true)) : WRep f := by
  obtain ⟨d,hd,h⟩ := poly_power p
  exact conventional_queries_WRep f d
    (fun x => (hsize x).trans ((h x.length).trans (Nat.le_succ _))) hP hB

#print axioms conventional_decider_BRep
#print axioms conventional_queries_WRep
#print axioms conventional_output_WRep
end
end ATG.PaperII.ConventionalWordBridge2437
