import Std
namespace R3581

theorem filterSplit {α : Type} (b : α → Bool) (xs : List α) :
    (xs.filter b).length + (xs.filter (fun x => !b x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h:b x <;> simp [h] at * <;> omega

theorem chooseHalf {α : Type} (b : α → Bool) (xs : List α) (k : Nat)
    (h : xs.length ≤ 2^(k+1))
    (h0 : xs.filter b ≠ [])
    (h1 : xs.filter (fun x => !b x) ≠ []) :
    ∃ bit : Bool, let ys := xs.filter (fun x => b x == bit)
      ys ≠ [] ∧ ys.length ≤ 2^k := by
  have hs := filterSplit b xs
  rw [Nat.pow_succ] at h
  by_cases h2 : (xs.filter b).length ≤ 2^k
  · exact ⟨true, by simpa using And.intro h0 h2⟩
  · have h3 : (xs.filter (fun x => !b x)).length ≤ 2^k := by omega
    exact ⟨false, by simpa using And.intro h1 h3⟩

/-- A finite sequence of half-reductions of a nonempty set, ending
    at a singleton. The external mask proof supplies each reduction. -/
inductive Halves : Nat → Nat → Prop
  | done : Halves 0 1
  | step {k a b : Nat} : 0<b → 2*b≤a → Halves k b → Halves (k+1) a

theorem halfLower {k a : Nat} (h : Halves k a) : 2^k≤a := by
  induction h with
  | done => decide
  | @step k a b _ hb hh ih =>
    rw [Nat.pow_succ]
    omega

/-- A fixed trace is irrelevant to uniqueness of the associated
    witness when any finite isolating mask picks exactly one witness. -/
theorem pairIsolation {Z X : Type} (trace : Z) (Valid Test : X→Prop)
    (w : X) (hv : Valid w) (ht : Test w)
    (unique : ∀ x, Valid x → Test x → x=w) :
    ∀ z a, (z=trace ∧ Valid a ∧ Test a) ↔ (z,a)=(trace,w) := by
  intro z a
  constructor
  · rintro ⟨hz,ha,hb⟩
    subst z
    rw [unique a ha hb]
  · intro h
    have hz : z=trace := congrArg Prod.fst h
    have ha : a=w := congrArg Prod.snd h
    subst a
    exact ⟨hz,hv,ht⟩

#print axioms filterSplit
#print axioms chooseHalf
#print axioms halfLower
#print axioms pairIsolation
end R3581
