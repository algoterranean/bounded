import Std
namespace D2370
theorem unionBudget (matched fallback q L B : Nat)
    (h1 : matched ≤ q) (h2 : fallback ≤ L*B) :
    matched+fallback ≤ q+L*B := Nat.add_le_add h1 h2
theorem budgetNecessary (N pass q C d : Nat) (h : N ≤ d*pass)
    (hp : pass ≤ q+C) : N ≤ d*(q+C) :=
    Nat.le_trans h (Nat.mul_le_mul_left d hp)
theorem unitIdentity {A : Type} (V : A → A → Prop)
    (h : ∀ i j, V i j ↔ i=j) (i j : A) (v : V i j) : i=j := (h i j).mp v
theorem absentKeyFails {A : Type} (O : List A) (F : A)
    (h : F ∉ O) (pass : Prop) (necessary : pass → F ∈ O) :
    ¬ pass := fun p => h (necessary p)
theorem twoBucket (N q C : Nat) (h : N ≤ q+C) (hq : 2*q ≤ N) :
    N ≤ 2*C := by omega
#print axioms unionBudget
#print axioms budgetNecessary
#print axioms unitIdentity
#print axioms absentKeyFails
#print axioms twoBucket
end D2370
