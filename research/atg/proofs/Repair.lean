import Std
namespace TrackA.Repair

-- Distance to the first legal candidate in each stack.
def cost : List Nat → Nat
  | [] => 0
  | x :: xs => x + cost xs

inductive Discard : List Nat → List Nat → Prop
  | here (x : Nat) (xs : List Nat) : Discard ((x+1)::xs) (x::xs)
  | there (x : Nat) {xs ys} : Discard xs ys → Discard (x::xs) (x::ys)

theorem dropOne {xs ys} (h : Discard xs ys) : cost xs = cost ys + 1 := by
  induction h with
  | here => simp only [cost]; omega
  | there _ _ ih => simp only [cost]; omega

inductive Steps : Nat → List Nat → List Nat → Prop
  | done (xs) : Steps 0 xs xs
  | next {n xs ys zs} : Discard xs ys → Steps n ys zs → Steps (n+1) xs zs

theorem budget {n xs ys} (h : Steps n xs ys) : n + cost ys = cost xs := by
  induction h with
  | done => simp
  | next d _ ih => have h1 := dropOne d; omega

-- Standard arithmetic only. No exponentiation axiom in PV is assumed.
theorem guard {M k j : Nat} (m : 1 ≤ M) (jok : k ≤ j) :
    (M * M^j)^k ≤ M^(j*(k+2)) := by
  rw [← Nat.pow_succ', ← Nat.pow_mul]
  apply Nat.pow_le_pow_right m
  rw [Nat.succ_mul, Nat.mul_add]
  omega

end TrackA.Repair
#print axioms TrackA.Repair.dropOne
#print axioms TrackA.Repair.budget
#print axioms TrackA.Repair.guard
