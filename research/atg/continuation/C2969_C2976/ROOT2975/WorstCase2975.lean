import Std
namespace WorstCase2975

/-- A finite output portfolio returns the first genuinely valid candidate. -/
def selectValid {W : Type} (valid : W → Bool) : List W → Option W
  | [] => none
  | w :: ws => if valid w then some w else selectValid valid ws

theorem portfolio_none_iff {W : Type} (valid : W → Bool) (ws : List W) :
    selectValid valid ws = none ↔ ∀ w ∈ ws, valid w = false := by
  induction ws with
  | nil => simp [selectValid]
  | cons w ws ih =>
    by_cases h : valid w = true
    · simp [selectValid,h]
    · have hf : valid w = false := by
        cases hv : valid w <;> simp_all
      simp [selectValid,hf,ih]

theorem portfolio_sound {W : Type} (valid : W → Bool) (ws : List W)
    (w : W) (h : selectValid valid ws = some w) :
    w ∈ ws ∧ valid w = true := by
  induction ws with
  | nil => simp [selectValid] at h
  | cons a ws ih =>
    by_cases ha : valid a = true
    · simp [selectValid,ha] at h
      subst w
      exact ⟨by simp,ha⟩
    · have hf : valid a = false := by cases h' : valid a <;> simp_all
      simp [selectValid,hf] at h
      obtain ⟨hm,hv⟩ := ih h
      exact ⟨by simp [hm],hv⟩

/-- Uniform threshold follows from an eventual threshold against EVERY choice sequence.
    In the proof application each x_n can be hardwired into a nonuniform adversary. -/
theorem sequence_to_uniform {X : Nat → Type}
    (inh : ∀ n, Nonempty (X n)) (bad : (n : Nat) → X n → Prop)
    (security : ∀ g : (n : Nat) → X n, ∃ N, ∀ n, N ≤ n → ¬ bad n (g n)) :
    ∃ N, ∀ n, N ≤ n → ∀ x, ¬ bad n x := by
  classical
  let g : (n : Nat) → X n := fun n =>
    if h : ∃ x, bad n x then Classical.choose h else Classical.choice (inh n)
  obtain ⟨N,hN⟩ := security g
  refine ⟨N,?_⟩
  intro n hn x hx
  have he : ∃ x, bad n x := ⟨x,hx⟩
  exact hN n hn (by simp [g,he,Classical.choose_spec he])

/-- On a common finite sample space, omission mass at least 1/2 survives
    a hard-table bad event of mass at most 1/16 and all other losses at most 1/16.
    The cardinality inequality is purely arithmetic, not an estimate of security. -/
theorem intersect_mass (total fail badHard badOther keep : Nat)
    (hf : total ≤ 2*fail) (hh : 16*badHard ≤ total)
    (ho : 16*badOther ≤ total) (hkeep : fail ≤ keep+badHard+badOther) :
    total ≤ 4*keep := by omega

/-- If a co-small exceptional event loses at most half a coherent mass,
    a uniform inverse-polynomial lower bound loses only a constant factor. -/
theorem discard_small (substantial exceptional retained : Nat)
    (h : substantial ≤ retained + exceptional)
    (he : 2*exceptional ≤ substantial) : substantial ≤ 2*retained := by omega

#print axioms portfolio_none_iff
#print axioms portfolio_sound
#print axioms sequence_to_uniform
#print axioms intersect_mass
#print axioms discard_small
end WorstCase2975
