import AdviceOldPhysical
import PaperIOrdinaryPointwise
import CompilerReduction

/-! Exact terminal-sentence transfer in the concrete full advice quotient.
The remaining input is native physical record production and signed
represented raw SAT agreement, not truth in an assumed model. -/
namespace ATG.AdviceNative2431
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open PaperI.NativeFormula PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open PaperI.OrdinaryVerifier PaperI.RankFormula PaperI.TerminalFormula PaperI.TransitionProof
open ATG.BinaryPVLiteralGrammar Filter ATG.PaperII
noncomputable section
set_option maxHeartbeats 2600000

def satCoords {U : Ultrafilter Nat} (F : SR U) : Prop :=
  ∃ A : SR U, ∀ᶠ m in (U : Filter Nat), RawParser.verify (F.val m).bits (A.val m).bits=true

theorem verifier_coord (U : Ultrafilter Nat) (F A : SR U) :
    Eval (oldModel U) (fun _ => (oldModel U).zero)
      (rawInputs (oldModel U) (sm F) (sm A)) ordinaryRawVerifierFormula ↔
    (∀ᶠ m in (U : Filter Nat), RawParser.verify (F.val m).bits (A.val m).bits=true) := by
  let r : Nat → NR U := fun _ => nrConst U 0
  let s : Nat → SR U := fun i => if i=0 then F else A
  have hr : oldN U r = (fun _ => (oldModel U).zero) := rfl
  have hs : oldS U s = rawInputs (oldModel U) (sm F) (sm A) := by
    funext i; by_cases hi : i=0 <;> simp [s,oldS,sm,rawInputs,hi]
  rw [←hr,←hs,bounded_coord]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall (fun m => by
    have he : stdN r m = (fun _ => stdCanonical.zero) := rfl
    have hf : stdS s m = rawInputs stdCanonical ⟨(F.val m).bits,ATG.BinaryPVCut.bits_canon _⟩
        ⟨(A.val m).bits,ATG.BinaryPVCut.bits_canon _⟩ := by
      funext i; by_cases hi : i=0 <;> simp [s,stdS,rawInputs,hi]
    rw [he,hf]
    exact PaperI.OrdinaryPointwise.ordinary_pointwise _ _)

theorem sat_coord (U : Ultrafilter Nat) (F : SR U) :
    OrdinarySatI (oldModel U) (sm F) ↔ satCoords F := by
  unfold OrdinarySatI satCoords
  constructor
  · rintro ⟨A,hA⟩
    let a : SR U := (fullHull U).pick A
    have ha : sm a = A := (fullHull U).pick_mk A
    rw [←ha] at hA
    exact ⟨a,(verifier_coord U F a).mp hA⟩
  · rintro ⟨a,ha⟩
    exact ⟨sm a,(verifier_coord U F a).mpr ha⟩

/-- Actual marked raw input: every canonical nonempty word has a true final
bit, but the converse used here also follows just from its length. -/
theorem marked_coord_nonzero (U : Ultrafilter Nat) (F : SR U) (n : NEnv (oldModel U)) (s : SEnv (oldModel U))
    (hs : s 0 = sm F) (h : Eval (oldModel U) n s markedFormula) :
    ∀ᶠ m in (U : Filter Nat), F.val m ≠ 0 := by
  obtain ⟨r,hr⟩ := oldN_surj U n
  obtain ⟨u,hu⟩ := oldS_surj U s
  rw [←hr,←hu,bounded_coord] at h
  have he : (fullHull U).qmk (u 0).val (u 0).property = (fullHull U).qmk F.val F.property := by
    exact (congrFun hu 0).trans hs
  have he' := ((fullHull U).mk_eq _ _ _ _).mp he
  apply (h.and he').mono
  intro m hm hz
  have ht := (markedFormula_semI stdCanonical std_satisfies_V0 (stdN r m) (stdS u m)).mp hm.1
  obtain ⟨k,hk,_⟩ := ht
  change ((u 0).val m).bits.length = (show Nat from k)+1 at hk
  rw [hm.2,hz,Nat.zero_bits,List.length_nil] at hk
  omega

structure NativeSolverData (U : Ultrafilter Nat) where
  code : SR U
  rank : SR U
  q : NR U
  b : NR U
  degree : NR U
  degree_pos : ∀ᶠ m in (U : Filter Nat), 1 ≤ degree.val m
  staticOK : ∀ᶠ m in (U : Filter Nat), Eval listModel
    (bodyEnv (q.val m) (b.val m))
    (fun i => if i=0 then (code.val m).bits else (rank.val m).bits)
    (staticFormula .decision)
  physical : ∀ F : SR U, (∀ᶠ m in (U : Filter Nat), F.val m ≠ 0) →
    ∃ v : Bool, ∃ t q' b' n : NR U, ∃ Z W : SR U,
      (∀ᶠ m in (U : Filter Nat), Eval listModel
        (dynamicEnv (q'.val m) (b'.val m) (n.val m) (t.val m))
        (traceStrings (code.val m).bits (Z.val m).bits (F.val m).bits) (firstRecord v)) ∧
      (∀ᶠ m in (U : Filter Nat), PaperI.Native.checkPackedClock
        (n.val m+2) (t.val m) (degree.val m) (W.val m).bits=true) ∧
      (v=true ↔ satCoords F)

/-- Direct literal old theory sentence, without requiring V0
comprehension or any other extra axioms. -/
theorem ordinary_literal (U : Ultrafilter Nat) (D : NativeSolverData U)
    (n : NEnv (oldModel U)) (s : SEnv (oldModel U)) :
    Holds (oldModel U) n s OrdinaryTDecFormula := by
  unfold OrdinaryTDecFormula
  simp only [Holds,Eval,evalTerm,push,validDecCodeFull_semI,clockedTerminalFull_semI,ordinaryRawSatFull_sem]
  refine ⟨sm D.code,nm D.degree,?_,old_valid_of_physical U D.code D.rank D.q D.b D.staticOK,?_⟩
  · exact (old_le_coord U (fun _ => 1) D.degree.val (small_const U 1) D.degree.property).mpr D.degree_pos
  · intro V hV
    let F : SR U := (fullHull U).pick V
    have he : sm F=V := (fullHull U).pick_mk V
    have hM : ∀ᶠ m in (U : Filter Nat), F.val m ≠ 0 :=
      marked_coord_nonzero U F _ _ he.symm hV
    obtain ⟨v,t,q,b,r,Z,W,htr,hcl,hval⟩ := D.physical F hM
    have ht := clocked_terminal_of_physical U v D.code F Z W q b r t D.degree htr hcl
    rw [he] at ht
    cases v with
    | true =>
      apply Or.inl
      refine ⟨ht,?_⟩
      rw [←he,sat_coord]
      exact hval.mp rfl
    | false =>
      apply Or.inr
      refine ⟨ht,?_⟩
      rw [←he,sat_coord]
      exact fun h => Bool.false_ne_true (hval.mpr h)

theorem binary_literal (U : Ultrafilter Nat) (D : NativeSolverData U) :
    ATG.BinaryPVFOL.Holds (fullHull U).model Fin.elim0 (closed OrdinaryTDecFormula) := by
  unfold closed
  exact (compile_exact (oldBridge U) _ _ _ _).mpr (ordinary_literal U D _ _)

theorem U2_literal_with_physical_and_cook (U : Ultrafilter Nat)
    (D : NativeSolverData U) {S : G2420.Hull.Solver (G2428.fullG U)}
    (C : G2436.FixedCook (G2428.fullG U) S) :
    ¬ATG.SevenNativeTheory2423.ProvableWith ATG.SevenNativeTheory2423.S2PlusExtra
      (ATG.BinaryPVFOL.Form.not (closed OrdinaryTDecFormula)) := by
  exact ATG.SevenNativeTheory2423.actual_nonproof_neg (G2436.fullS2Cook U C) (binary_literal U D)

#print axioms verifier_coord
#print axioms sat_coord
#print axioms marked_coord_nonzero
#print axioms ordinary_literal
#print axioms binary_literal
#print axioms U2_literal_with_physical_and_cook
end
end ATG.AdviceNative2431
