import Std
namespace ROOT2111

-- Difference-of-two-NP-event discrepancy arithmetic.
theorem mask_difference (u u1 uv uv1 : Int)
    (lo : -1 ≤ u1-u) (hi : u1-u≤1)
    (lo2 : -1 ≤ uv1-uv) (hi2 : uv1-uv≤1) :
    -2 ≤ (u1-uv1)-(u-uv) ∧ (u1-uv1)-(u-uv)≤2 := by omega

theorem union_match (m p m1 p1 err : Int)
    (hm : m1-m≤err) (hp : p-p1≤err) :
    p1 + (2*(m-p)-(m1-p1)) ≥ m - 3*err := by omega

-- General recurrence in integer scaled units, no probabilistic premise.
theorem one_step (p q E : Nat) (h : p≤2*q+E) : p-E≤2*q := by omega

theorem two_steps (p q r E : Nat)
    (h1 : p≤2*q+E) (h2 : q≤2*r+E) : p≤4*r+3*E := by omega

def unfoldBudget (p : Nat → Nat) (E : Nat) : Nat → Nat → Nat
  | 0, i => p i
  | k+1, i => 2 * unfoldBudget p E k (i+1) + E

theorem iter_bound (p : Nat → Nat) (E k : Nat)
    (step : ∀ i, p i ≤ 2*p (i+1)+E) :
    ∀ i, p i ≤ unfoldBudget p E k i := by
  induction k with
  | zero => intro i; exact Nat.le_refl _
  | succ k ih =>
    intro i
    have h := ih (i+1)
    have stepI := step i
    simp [unfoldBudget]
    omega

theorem normalized_sign {Raw Key : Type} (sat : Raw → Prop)
    (rep : Key → Raw) (norm : Raw → Key) (pres : ∀ f,sat f ↔ sat (rep (norm f)))
    (bit : Key → Bool) (correct : ∀ k, bit k=true ↔ sat (rep k))
    (f : Raw) : bit (norm f)=true ↔ sat f :=
  (correct (norm f)).trans (pres f).symm

theorem local_response {W : Type} (valid : W → Prop) (submitted : W)
    (b : Bool) (truth : b=true ↔ ∃ w, valid w) :
    if b then ∃ w, valid w else ¬valid submitted := by
  cases b
  · simp
    intro h
    have e := truth.mpr ⟨submitted,h⟩
    contradiction
  · exact truth.mp rfl

theorem completion_or_escape (win complete covered : Prop)
    (pass : covered → complete) (noc : win → ¬complete) (w : win) :
    ¬covered :=
  fun h => noc w (pass h)

#print axioms mask_difference
#print axioms union_match
#print axioms one_step
#print axioms two_steps
#print axioms iter_bound
#print axioms normalized_sign
#print axioms local_response
#print axioms completion_or_escape
end ROOT2111
