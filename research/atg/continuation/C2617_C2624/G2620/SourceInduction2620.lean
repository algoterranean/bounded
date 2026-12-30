import Locator2620
namespace ATG.G2620
/-- Exact local Skolem cap identity: evaluator query arguments may be
truncated at a bound depending on the current index. -/
def capLoc (C k endcap p : Nat) (K : Nat→Nat) (B : Nat→Nat→Bool) : Nat :=
  min C (locate (fun i=>B i (min (K i) p)) (min endcap (2^k)))
theorem capLoc_exact (C k n p : Nat) (hc:C≤2^k)
    (A : Nat→Nat→Bool) (K : Nat→Nat) (B : Nat→Nat→Bool)
    (h : ∀ i p, B i (min (K i) p)=A i p) :
    capLoc C k (min n (2^k)) p K B=min C (locate (fun i=>A i p) n) := by
  unfold capLoc
  have he:(fun i=>B i (min (K i) p))=(fun i=>A i p):=funext (fun i=>h i p)
  rw [he]
  rw [Nat.min_eq_left (Nat.min_le_right _ _)]
  exact (locate_clip _ _ _ _ hc).symm
/-- Universal Skolem transition consequence gives genuine induction
for the named predicate in any carrier, without induction assumed. -/
theorem source_induction {α : Type} (zero : α) (succ : α→α) (A : α→Prop)
    (S : α→α) (sk : ∀ n, A zero → ¬A n → A (S n) ∧ ¬A (succ (S n)))
    (base : A zero) (step : ∀ i, A i→A (succ i)) : ∀ n,A n := by
  intro n
  by_cases h:A n
  · exact h
  · exact False.elim ((sk n base h).2 (step _ (sk n base h).1))
#print axioms capLoc_exact
#print axioms source_induction
end ATG.G2620
