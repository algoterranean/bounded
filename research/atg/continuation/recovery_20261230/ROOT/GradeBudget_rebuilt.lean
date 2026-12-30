import Std
namespace GradeBudget
def slack : List Nat → Nat
  | [] => 0
  | d :: ds => d + 1 + slack ds
theorem slack_cons (d : Nat) (ds : List Nat) :
    slack ds + d + 1 = slack (d :: ds) := by
  simp [slack]
  omega
theorem tail_room (K t d : Nat) (ds : List Nat)
    (h : t + slack (d :: ds) ≤ K) : t + d + 1 + slack ds ≤ K := by
  simp [slack] at h
  omega
theorem room_after_increase (K t s inc : Nat)
    (h : t + s + inc ≤ K) : (t + inc) + s ≤ K := by omega
theorem split_room (K t a b c : Nat) (h : t + a + b + c ≤ K) :
    t + a ≤ K ∧ t + b ≤ K ∧ t + c ≤ K := by omega
theorem paid_rule_chain {Q : Nat → Prop} (K t : Nat) (ds : List Nat)
    (step : ∀ t d tail, t + slack (d :: tail) ≤ K →
      Q (t + d + 1) → Q t)
    (base : ∀ u ≤ K, Q u)
    (h : t + slack ds ≤ K) : Q t := by
  induction ds generalizing t with
  | nil => exact base t (by simpa [slack] using h)
  | cons d ds ih =>
    apply step t d ds h
    exact ih (t + d + 1) (tail_room K t d ds h)
#print axioms slack_cons
#print axioms tail_room
#print axioms room_after_increase
#print axioms split_room
#print axioms paid_rule_chain
end GradeBudget
