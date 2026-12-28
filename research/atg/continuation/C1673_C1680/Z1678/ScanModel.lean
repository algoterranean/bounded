import Std
namespace CycleZ1678

/-- Only the local ordinary-PV primitive identities used by the fixed
open first-difference PIND instance. Carrier need not be standard Nat. -/
structure ScanModel where
  A : Type
  zero : A
  succ : A → A
  pred : A → A
  half : A → A
  len : A → A
  le : A → A → Prop
  lt : A → A → Prop
  bit : A → A → Bool
  fd : A → A → A → A
  lenZero : len zero = zero
  ltZero : ∀ i, ¬ lt i zero
  lenStep : ∀ y, y ≠ zero → len y = succ (len (half y))
  succNe : ∀ j, succ j ≠ zero
  predSucc : ∀ j, pred (succ j) = j
  leRefl : ∀ j, le j j
  leStep : ∀ a b, le a b → le a (succ b)
  ltStepSplit : ∀ i j, lt i (succ j) → lt i j ∨ i=j
  base : ∀ x z, fd zero x z = zero
  stepKeep : ∀ y x z, y ≠ zero → fd (half y) x z ≠ zero →
    fd y x z = fd (half y) x z
  stepEqual : ∀ y x z, y ≠ zero → fd (half y) x z = zero →
    bit x (len (half y)) = bit z (len (half y)) → fd y x z = zero
  stepDiff : ∀ y x z, y ≠ zero → fd (half y) x z = zero →
    bit x (len (half y)) ≠ bit z (len (half y)) → fd y x z = succ (len (half y))

def Inv (M : ScanModel) (x z i y : M.A) : Prop :=
  let r := M.fd y x z
  (r=M.zero → M.lt i (M.len y) → M.bit x i=M.bit z i) ∧
  (r≠M.zero → M.le r (M.len y) ∧
    M.bit x (M.pred r) ≠ M.bit z (M.pred r) ∧
    (M.lt i (M.pred r) → M.bit x i=M.bit z i))

theorem inv_base (M : ScanModel) (x z i : M.A) :
    Inv M x z i M.zero := by
  unfold Inv
  rw [M.base,M.lenZero]
  exact ⟨fun _ h => False.elim (M.ltZero _ h),fun h => False.elim (h rfl)⟩

theorem inv_step (M : ScanModel) (x z i y : M.A)
    (ih : Inv M x z i (M.half y)) : Inv M x z i y := by
  classical
  by_cases hy : y=M.zero
  · subst y; exact inv_base M x z i
  · have hj := M.lenStep y hy
    by_cases hr : M.fd (M.half y) x z ≠ M.zero
    · have he : M.fd y x z = M.fd (M.half y) x z := M.stepKeep y x z hy hr
      have ih' := ih.2 hr
      unfold Inv
      rw [he,hj]
      exact ⟨fun h => False.elim (hr h),fun _ =>
        ⟨M.leStep _ _ ih'.1, ih'.2⟩⟩
    · have hz : M.fd (M.half y) x z=M.zero := by
        classical
        by_cases h : M.fd (M.half y) x z=M.zero
        · exact h
        · exact False.elim (hr h)
      by_cases hb : M.bit x (M.len (M.half y)) = M.bit z (M.len (M.half y))
      · have he : M.fd y x z = M.zero := M.stepEqual y x z hy hz hb
        unfold Inv
        rw [he,hj]
        constructor
        · intro _ hi
          cases M.ltStepSplit _ _ hi with
          | inl h => exact ih.1 hz h
          | inr h => simpa [h] using hb
        · intro h; exact False.elim (h rfl)
      · have he : M.fd y x z = M.succ (M.len (M.half y)) := M.stepDiff y x z hy hz hb
        unfold Inv
        rw [he,hj]
        dsimp
        rw [M.predSucc]
        exact ⟨fun h => False.elim (M.succNe _ h),fun _ =>
          ⟨M.leRefl _,hb,fun hi => ih.1 hz hi⟩⟩

/-- Exactly the open PIND instance for Inv with arbitrary free x,z,i.
No induction on a quantified correctness formula required. -/
theorem first_difference_in_any_model (M : ScanModel)
    (pind : ∀ x z i : M.A, Inv M x z i M.zero →
        (∀ y, Inv M x z i (M.half y) → Inv M x z i y) →
        ∀ y, Inv M x z i y) (x z i y : M.A) : Inv M x z i y :=
  pind x z i (inv_base M x z i) (inv_step M x z i) y

theorem first_difference_open_result (M : ScanModel)
    (pind : ∀ x z i : M.A, Inv M x z i M.zero →
        (∀ y, Inv M x z i (M.half y) → Inv M x z i y) →
        ∀ y, Inv M x z i y) (x z y : M.A) (h : M.fd y x z=M.zero) :
    ∀ i, M.lt i (M.len y) → M.bit x i=M.bit z i :=
  fun i hi => (first_difference_in_any_model M pind x z i y).1 h hi

#print axioms inv_base
#print axioms inv_step
#print axioms first_difference_in_any_model
#print axioms first_difference_open_result
end CycleZ1678
