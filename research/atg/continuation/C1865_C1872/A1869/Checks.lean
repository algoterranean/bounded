import Std

namespace A1869
abbrev Memo := Nat → Option Nat

def Hit (f g : Memo) (k : Nat) : Prop := ∃ v, f k = some v ∧ g k = some v

theorem stableCover (f g : Memo) (keys : List Nat)
    (h : ∀ k, k ∈ keys → Hit f g k) :
    ∀ k, k ∈ keys → f k = g k := by
  intro k hk
  obtain ⟨v, h1, h2⟩ := h k hk
  exact h1.trans h2.symm

def run (m : Memo) (step : Nat → Nat) : Nat → Nat → Nat
  | 0, s => s
  | n+1, s => run m step n ((m (step s)).getD 0)

theorem adaptiveReplay (f g : Memo) (step : Nat → Nat) (keys : List Nat)
    (h : ∀ k, k ∈ keys → Hit f g k) (fuel s : Nat)
    (cover : ∀ t, t < fuel → step (run f step t s) ∈ keys) :
    run f step fuel s = run g step fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    have eq : f (step s) = g (step s) := stableCover f g keys h _ (cover 0 (Nat.zero_lt_succ n))
    simp only [run, eq]
    apply ih
    intro t ht
    have hx := cover (t+1) (by omega)
    simpa only [run, eq] using hx

theorem ordDescent (a b : Nat) (h : b < a) : b + 1 ≤ a := Nat.succ_le_of_lt h

theorem requestProfileNoRankNeeded (i j k : Nat) (h : j < i) (h2 : k < j) : k < i := Nat.lt_trans h2 h

theorem boundedOutputs (h n : Nat) : 2^h ≤ 2^(h+n) := by
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms adaptiveReplay
#print axioms boundedOutputs
end A1869
