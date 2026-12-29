import Std
namespace L2350
theorem hard_no_success (Success : Nat → Prop) (Kt Lower Upper : Nat → Nat)
    (N : Nat) (hard : ∀ n, N ≤ n → Lower n < Kt n)
    (desc : ∀ n, Success n → Kt n ≤ Upper n)
    (horizon : ∀ n, N ≤ n → Upper n ≤ Lower n) :
    ∀ n, N ≤ n → ¬ Success n := by
  intro n hn hs
  exact (Nat.not_lt_of_ge (Nat.le_trans (desc n hs) (horizon n hn))) (hard n hn)
theorem masked_horizon (S Success : Nat → Prop) (N : Nat)
    (h : ∀ n, N ≤ n → ¬ Success n) :
    ∀ n, S n ∧ Success n → n < N := by
  intro n hn
  exact Nat.lt_of_not_ge (fun h' => h n h' hn.2)
theorem strict_margin (a b c : Nat) (ha : a ≤ b) (hc : b < c) : a < c :=
  Nat.lt_of_le_of_lt ha hc
theorem masked_bound (hits N : Nat) (h : hits ≤ N) (masked : Nat) (hm : masked ≤ hits) :
    masked ≤ N := Nat.le_trans hm h
theorem candidate_projection (Seed W : Type) (find : Seed → W) (ok : W → Prop)
    (someGood : ∃ s, ok (find s)) : ∃ w, ok w := by
  obtain ⟨s,hs⟩ := someGood
  exact ⟨find s,hs⟩
#print axioms hard_no_success
#print axioms masked_horizon
#print axioms strict_margin
#print axioms masked_bound
#print axioms candidate_projection
end L2350
