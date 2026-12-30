import Std
namespace PositivePack2987

-- Represented witness values, whereas the index type may contain
-- ambient indices not represented in the hull. A true-open actual
-- first-unmarked scan supplies a represented index when needed.
theorem collect_mask {I W : Type} (represented : I → Prop)
    (mask : I → Bool) (slot : I → W) (R : I → W → Prop)
    (marked : ∀ i, mask i = true → R i (slot i))
    (unmarked : ∀ i, represented i → mask i = false → ∀ w, ¬R i w)
    (scan : (∃ i, mask i = false) → ∃ i, represented i ∧ mask i = false)
    (all : ∀ i, represented i → ∃ w, R i w) :
    ∀ i, R i (slot i) := by
  intro i
  cases hh : mask i
  · obtain ⟨j,hrep,hzero⟩ := scan ⟨i,hh⟩
    obtain ⟨w,hw⟩ := all j hrep
    exact False.elim (unmarked j hrep hzero w hw)
  · exact marked i hh

theorem choose_good {I W : Type} (represented : I → Prop)
    (mask : I → Bool) (Bad : I → W → Prop) (repW : W → Prop)
    (marked : ∀ i, mask i = true → ∃ w, Bad i w)
    (unmarked : ∀ i, represented i → mask i = false → ∀ w, repW w → ¬Bad i w)
    (scan : (∃ i, mask i = false) → ∃ i, represented i ∧ mask i = false)
    (good : ∃ i, ∀ w, ¬Bad i w) :
    ∃ i, represented i ∧ ∀ w, repW w → ¬Bad i w := by
  obtain ⟨j,hj⟩ := good
  have hz : mask j = false := by
    cases h : mask j
    · rfl
    · obtain ⟨w,hw⟩ := marked j h
      exact False.elim (hj w hw)
  obtain ⟨i,hi,hz'⟩ := scan ⟨j,hz⟩
  exact ⟨i,hi,unmarked i hi hz'⟩

-- Exact finite chain scan: an explicit mask starting false at endpoint
-- and true at base has an adjacent true-to-false transition.
theorem first_drop (m : Nat → Bool) (n : Nat) (h0 : m 0 = true)
    (hn : m n = false) : ∃ i<n, m i = true ∧ m (i+1) = false := by
  induction n with
  | zero => rw [h0] at hn; contradiction
  | succ n ih =>
    cases hm : m n
    · obtain ⟨i,hi,htrue,hfalse⟩ := ih hm
      exact ⟨i,by omega,htrue,hfalse⟩
    · exact ⟨n,by omega,hm,hn⟩

-- If a fixed finite portfolio succeeds somewhere, deterministic first
-- valid selection succeeds; ordinary PPT repeated sampling then yields
-- a TFZPP witness finder. Exact local logical step only.
def firstValid {W : Type} (v : W → Bool) : List W → Option W
  | [] => none
  | w::ws => if v w then some w else firstValid v ws

theorem portfolio_failure {W : Type} (v : W → Bool) (ws : List W) :
    firstValid v ws = none ↔ ∀ w ∈ ws, v w = false := by
  induction ws with
  | nil => simp [firstValid]
  | cons w ws ih =>
    cases h : v w <;> simp [firstValid,h,ih]

#print axioms collect_mask
#print axioms choose_good
#print axioms first_drop
#print axioms portfolio_failure
end PositivePack2987
