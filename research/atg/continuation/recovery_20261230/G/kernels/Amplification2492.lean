import Std
namespace ATG.PA2492
def tensorSupport {W : Type} (v : W → Bool) (N : Nat)
    (w : Fin N → W) : Prop := ∀ i, v (w i) = true
theorem support_extract {W : Type} {v : W → Bool} {N : Nat}
    (hN : 0 < N) {w : Fin N → W} (h : tensorSupport v N w) :
    v (w ⟨0,hN⟩) = true := h ⟨0,hN⟩
theorem support_lift {W : Type} {v : W → Bool} {N : Nat}
    {w : W} (h : v w = true) : tensorSupport v N (fun _ => w) :=
  fun _ => h
theorem power_nonzero_iff {W : Type} {v : W → Bool} {N : Nat}
    (hN : 0 < N) :
    (∃ w : Fin N → W, tensorSupport v N w) ↔ ∃ w, v w = true := by
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w ⟨0,hN⟩,support_extract hN hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨fun _ => w,support_lift hw⟩
theorem paid_exponent_bound {N n d ell T : Nat}
    (hlog : n+2 ≤ 2^ell) (hwrite : 2^N ≤ T)
    (hclock : T ≤ (n+2)^d) : N ≤ ell*d := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_mul]
  exact Nat.le_trans hwrite (Nat.le_trans hclock (Nat.pow_le_pow_left hlog d))
theorem paid_exponent_input_credit {N n d ell T : Nat}
    (hd : 1 ≤ d) (hlog : n+2 ≤ 2^ell)
    (hwrite : 2^N ≤ n+T) (hclock : T ≤ (n+2)^d) :
    N ≤ ell*d+1 := by
  have hn : n ≤ (n+2)^d := by
    have hi : (n+2)^1 ≤ (n+2)^d := Nat.pow_le_pow_right (by omega) hd
    simp at hi
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.pow_succ, Nat.pow_mul]
  have h1 : n+T ≤ 2*(n+2)^d := by omega
  have h2 := Nat.pow_le_pow_left hlog d
  omega
theorem positive_gap_necessary {A B N E : Nat}
    (h : N*B+E < N*A) : B < A := by
  apply Nat.lt_of_not_ge
  intro hBA
  have hh := Nat.mul_le_mul_left N hBA
  omega
theorem gap_amplifies_fixed_error {A B E : Nat} (h : B < A) :
    (E+1)*B+E < (E+1)*A := by
  have hB : B+1 ≤ A := h
  have hi := Nat.mul_le_mul_left (E+1) hB
  rw [Nat.mul_add, Nat.mul_one] at hi
  omega
theorem budgeted_gap {A B N E n d ell T : Nat}
    (hlog : n+2 ≤ 2^ell) (hwrite : 2^N ≤ T)
    (hclock : T ≤ (n+2)^d) (hgap : N*B+E < N*A) :
    B < A ∧ E < ell*d*(A-B) := by
  have hBA := positive_gap_necessary hgap
  have hAB : B ≤ A := Nat.le_of_lt hBA
  have heq : B+(A-B)=A := Nat.add_sub_of_le hAB
  have hh : N*A=N*B+N*(A-B) := by
    exact (congrArg (fun x => N*x) heq).symm.trans (Nat.mul_add N B (A-B))
  have hE : E < N*(A-B) := by omega
  have hN := paid_exponent_bound hlog hwrite hclock
  exact ⟨hBA, Nat.lt_of_lt_of_le hE (Nat.mul_le_mul_right (A-B) hN)⟩
#print axioms support_extract
#print axioms power_nonzero_iff
#print axioms paid_exponent_bound
#print axioms paid_exponent_input_credit
#print axioms positive_gap_necessary
#print axioms gap_amplifies_fixed_error
#print axioms budgeted_gap
end ATG.PA2492
