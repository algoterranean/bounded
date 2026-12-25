import BoundedSelectorEval
import NonstandardStrings
import Mathlib.Data.Nat.Find

/-! The actual numerical selector is lifted coordinatewise through the
genuine ultrapower. No choice of new representatives is required:
the supplied finite tuple's coordinate algorithm provides the witness.
This lemma is usable whenever an admissible coordinate family is
closed under these explicit operations. -/
namespace ATG.CoordinateSelector
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.TwoSorted Filter
noncomputable section

theorem raw_eq_std : BoundedSelectorEval.raw = stdModel := rfl

def selectedSeq (t : NTerm) (p : Formula) (n : NR) (s : SR) : Nat → Nat :=
  fun i => BoundedSelectorEval.select t p (natAt n i) (strAt s i)

theorem selected_fits (t : NTerm) (p : Formula) (n : NR) (s : SR) :
    ambient.le (ofSeq (selectedSeq t p n s)) (evalTerm ambient (Nrep n) (Srep s) t) := by
  rw [eval_term_seq]
  apply (leM_seq _ _).mpr
  apply Filter.Eventually.of_forall
  intro i
  change BoundedSelectorEval.select t p (natAt n i) (strAt s i) ≤
    evalTerm stdModel (natAt n i) (strAt s i) t
  change BoundedSelectorEval.select t p (natAt n i) (strAt s i) ≤ evalTerm BoundedSelectorEval.raw (natAt n i) (strAt s i) t
  rw [← BoundedSelectorEval.tn_correct]
  exact BoundedSelectorEval.select_fits t p _ _

theorem selected_correct (t : NTerm) (p : Formula) (n : NR) (s : SR)
    (h : Eval ambient (Nrep n) (Srep s) (.someLE t p)) :
    Eval ambient (push (ofSeq (selectedSeq t p n s)) (Nrep n)) (Srep s) p := by
  rw [push_rep]
  apply (bounded_los p _ _).mpr
  have hw := (bounded_los (.someLE t p) _ _).mp h
  apply hw.mono
  intro i hi
  rw [push_at]
  change Eval BoundedSelectorEval.raw (natAt n i) (strAt s i) (.someLE t p) at hi
  change Eval BoundedSelectorEval.raw (push (selectedSeq t p n s i) (natAt n i)) (strAt s i) p
  exact BoundedSelectorEval.select_correct t p _ _ hi

theorem selected_witness (t : NTerm) (p : Formula) (n : NR) (s : SR)
    (h : Eval ambient (Nrep n) (Srep s) (.someLE t p)) :
    ambient.le (ofSeq (selectedSeq t p n s)) (evalTerm ambient (Nrep n) (Srep s) t) ∧
      Eval ambient (push (ofSeq (selectedSeq t p n s)) (Nrep n)) (Srep s) p :=
  ⟨selected_fits t p n s, selected_correct t p n s h⟩

/-- If a represented output is one of the admissible coordinate functions,
its coordinate correctness cannot fail on a U-large set. A single universal
assumption of U-large failure for every allowed representative therefore
gives actual omission of a bounded string witness. -/
theorem omit_bounded (p : Formula) (n : NR) (s : SR)
    (Allowed : (Nat → List Bool) → Prop)
    (h : ∀ w, Allowed w → ∀ᶠ i in (U : Filter Nat),
      ¬ Eval stdModel (natAt n i) (push (w i) (strAt s i)) p) :
    ¬ ∃ w, Allowed w ∧ Eval ambient (Nrep n) (push (ofStrings w) (Srep s)) p := by
  rintro ⟨w,hw,hp⟩
  have hs : Srep (push w s) = push (ofStrings w) (Srep s) := by
    funext j; cases j <;> rfl
  rw [← hs] at hp
  have hp' := (bounded_los p _ _).mp hp
  have hp'' : ∀ᶠ i in (U : Filter Nat),
      Eval stdModel (natAt n i) (push (w i) (strAt s i)) p :=
    hp'.mono fun i hi => by
      have he : strAt (push w s) i = push (w i) (strAt s i) := by
        funext j; cases j <;> rfl
      rw [he] at hi
      exact hi
  exact (Ultrafilter.eventually_not (f := U)).mp (h w hw) hp''


/-- A countable sequence of actual finite-list avoidance requirements has
one common representative if each finite prefix can be met on a U-large
set of coordinates. The witness is chosen at a slowly growing valid
finite stage, not by assuming a countable intersection belongs to U. -/
theorem common_avoidance {α : Type} [Nonempty α] (R : Nat → Nat → α → Prop)
    (h : ∀ k, ∀ᶠ i in (U : Filter Nat), ∃ a, ∀ j < k, R j i a) :
    ∃ f : Nat → α, ∀ j, ∀ᶠ i in (U : Filter Nat), R j i (f i) := by
  classical
  let P (i k : Nat) : Prop := ∃ a : α, ∀ j < k, R j i a
  let d (i : Nat) := Nat.findGreatest (P i) i
  have hzero : ∀ i, P i 0 := by
    intro i
    exact ⟨Classical.choice inferInstance,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  have hd : ∀ i, P i (d i) := fun i =>
    Nat.findGreatest_spec (Nat.zero_le i) (hzero i)
  let f : Nat → α := fun i => Classical.choose (hd i)
  refine ⟨f,fun j => ?_⟩
  have hj := h (j+1)
  have hi := eventually_above j
  filter_upwards [hj,hi] with i hPi hji
  have hle : j+1 ≤ d i := Nat.le_findGreatest (Nat.succ_le_of_lt hji) hPi
  exact Classical.choose_spec (hd i) j (by omega)

#print axioms raw_eq_std
#print axioms selected_fits
#print axioms selected_correct
#print axioms selected_witness
#print axioms omit_bounded
#print axioms common_avoidance
end
end ATG.CoordinateSelector
