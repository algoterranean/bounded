import Lean

namespace RankFollowup.Ladder
universe u v
variable {M : Type u → Type u → Type v}
variable (mul : {I J K : Type u} → M I J → M J K → M I K)
variable (idM : {I : Type u} → M I I)
variable (zeroM : {I J : Type u} → M I J)
variable (assoc : ∀ {I J K L : Type u} (A : M I J) (B : M J K) (C : M K L),
  mul (mul A B) C = mul A (mul B C))
variable (id_mul : ∀ {I J : Type u} (A : M I J), mul idM A = A)
variable (mul_id : ∀ {I J : Type u} (A : M I J), mul A idM = A)
variable (zero_mul : ∀ {I J K : Type u} (A : M J K), mul (zeroM (I:=I)) A = zeroM)
variable (mul_zero : ∀ {I J K : Type u} (A : M I J), mul A (zeroM (J:=K)) = zeroM)

def powR {I : Type u} (A : M I I) : Nat → M I I
  | 0 => idM
  | k+1 => mul (powR A k) A

def powL {I : Type u} (A : M I I) : Nat → M I I
  | 0 => idM
  | k+1 => mul A (powL A k)

include assoc id_mul mul_id in
theorem cancel_succ {I : Type u} (V U : M I I) (h : mul V U = idM)
    (i j : Nat) :
    mul (powR (M := M) mul idM V (i+1)) (powL (M := M) mul idM U (j+1)) =
      mul (powR (M := M) mul idM V i) (powL (M := M) mul idM U j) := by
  simp only [powR, powL]
  rw [assoc, ← assoc V U, h, id_mul]

include assoc id_mul mul_id in
theorem cancel_left {I : Type u} (V U : M I I) (h : mul V U = idM)
    (i k : Nat) :
    mul (powR (M := M) mul idM V i) (powL (M := M) mul idM U (k+i)) =
      powL (M := M) mul idM U k := by
  induction i with
  | zero => simp only [Nat.add_zero, powR, id_mul]
  | succ i ih =>
    change mul (powR (M := M) mul idM V (i+1)) (powL (M := M) mul idM U ((k+i)+1)) = powL (M := M) mul idM U k
    exact (cancel_succ (M := M) mul idM assoc id_mul mul_id V U h i (k+i)).trans ih

include assoc id_mul mul_id in
theorem cancel_right {I : Type u} (V U : M I I) (h : mul V U = idM)
    (i k : Nat) :
    mul (powR (M := M) mul idM V (k+i)) (powL (M := M) mul idM U i) =
      powR (M := M) mul idM V k := by
  induction i with
  | zero => simp only [Nat.add_zero, powL, mul_id]
  | succ i ih =>
    rw [Nat.add_succ, cancel_succ (M := M) mul idM assoc id_mul mul_id V U h, ih]

include assoc id_mul mul_id zero_mul mul_zero in
theorem ladder_entry {I J : Type u} (V U : M I I) (a : M J I) (b : M I J)
    (h : mul V U = idM) (ha : mul a U = zeroM)
    (hb : mul V b = zeroM) (hab : mul a b = idM)
    (i j : Nat) :
    mul (mul a (mul (powR (M := M) mul idM V i) (powL (M := M) mul idM U j))) b =
      if i=j then idM else zeroM := by
  by_cases hEq : i=j
  · subst j
    have he := cancel_left (M := M) mul idM assoc id_mul mul_id V U h i 0
    simp only [Nat.zero_add, powL] at he
    rw [he, mul_id, hab, if_pos rfl]
  · rw [if_neg hEq]
    by_cases hlt : i<j
    · have hj : j = (j-i-1+1)+i := by omega
      have he := cancel_left (M := M) mul idM assoc id_mul mul_id V U h i (j-i-1+1)
      rw [← hj] at he
      rw [he]
      simp only [powL]
      rw [← assoc a U, ha, zero_mul, zero_mul]
    · have hi : i = (i-j-1+1)+j := by omega
      have he := cancel_right (M := M) mul idM assoc id_mul mul_id V U h j (i-j-1+1)
      rw [← hi] at he
      rw [he]
      simp only [powR]
      rw [assoc a, assoc, hb, mul_zero, mul_zero]

#print axioms cancel_succ
#print axioms cancel_left
#print axioms cancel_right
#print axioms ladder_entry
end RankFollowup.Ladder
