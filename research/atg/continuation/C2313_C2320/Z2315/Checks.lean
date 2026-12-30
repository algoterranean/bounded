import Init
namespace Z2315

theorem power_startup_bound (S : Nat → Nat) (A C : Nat)
    (h0 : S 0 ≤ 2^A) (hs : ∀ n, S (n+1) ≤ (S n)^C) :
    ∀ n, S n ≤ 2^(A*C^n) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    calc
      S (n+1) ≤ (S n)^C := hs n
      _ ≤ (2^(A*C^n))^C := Nat.pow_le_pow_left ih C
      _ = 2^(A*C^(n+1)) := by rw [← Nat.pow_mul, Nat.pow_succ, Nat.mul_assoc]

theorem native_clock_fit (T b d a h : Nat) (hb : 2 ≤ b)
    (hd : a+h ≤ d) (ht : T ≤ 2^h * b^a) : T ≤ b^d := by
  calc
    T ≤ 2^h * b^a := ht
    _ ≤ b^h * b^a := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
    _ = b^(a+h) := by rw [← Nat.pow_add, Nat.add_comm]
    _ ≤ b^d := Nat.pow_le_pow_right (by omega) hd

theorem earlier_invalid {F W : Type} (Val : F → W → Prop)
    (f : Nat → F) (w : Nat → W)
    (failure : ∀ i j, j<i → ¬ Val (f i) (w j))
    (diagonal : ∀ i, Val (f i) (w i))
    (i j : Nat) (h : j<i) : ¬ Val (f i) (w j) ∧ Val (f i) (w i) :=
  ⟨failure i j h, diagonal i⟩

theorem local_root_zero (a : Int) : a-a=0 := Int.sub_self a

theorem degree_budget (d k b : Nat) (h : d*k<b) : d*k+1≤b := by omega

#print axioms power_startup_bound
#print axioms native_clock_fit
#print axioms earlier_invalid
#print axioms local_root_zero
#print axioms degree_budget
end Z2315
