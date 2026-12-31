import Std
namespace Root3391

theorem stage_cap_fits {H A prev next slack : Nat}
    (hH : A+1 ≤ H) (hgap : H*prev ≤ next) (hs : slack ≤ prev) :
    A*prev + slack ≤ next := by
  calc
    A*prev+slack ≤ A*prev+prev := Nat.add_le_add_left hs _
    _ = (A+1)*prev := by simp [Nat.add_mul]
    _ ≤ H*prev := Nat.mul_le_mul_right _ hH
    _ ≤ next := hgap

theorem ratio_iterate (L : Nat → Nat) (K : Nat)
    (h : ∀ i, L (i+1) ≤ K * L i) (i : Nat) :
    L i ≤ K^i * L 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      L (i+1) ≤ K*L i := h i
      _ ≤ K*(K^i*L 0) := Nat.mul_le_mul_left K ih
      _ = K^(i+1)*L 0 := by rw [Nat.pow_succ, Nat.mul_comm (K^i) K, Nat.mul_assoc]

theorem scale_from_first {L H m : Nat}
    (hH : 0 < H) (hm : m = L/H) :
    H*m ≤ L := by
  rw [hm, Nat.mul_comm]
  exact Nat.div_mul_le_self _ _

theorem base2_clock {d n t : Nat} (h : t ≤ 2^d) :
    t ≤ (n+2)^d :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) _)

-- Repeat sign is true SAT membership, not the supplied challenge.
theorem validated_sign_same {F W : Type} (Val : F → W → Prop) (f : F)
    (a b : Option W) (verify : F → Option W → Bool)
    (h : ∀ c, verify f c = true ↔ ∃ w, c = some w ∧ Val f w)
    (complete_a : (∃ w, Val f w) → verify f a = true)
    (complete_b : (∃ w, Val f w) → verify f b = true) :
    verify f a = verify f b := by
  cases ha : verify f a with
  | true =>
    obtain ⟨w,_,hw⟩ := (h a).mp ha
    exact (complete_b ⟨w,hw⟩).symm
  | false =>
    cases hb : verify f b with
    | false => rfl
    | true =>
      obtain ⟨w,_,hw⟩ := (h b).mp hb
      have ht := complete_a ⟨w,hw⟩
      rw [ha] at ht
      contradiction

#print axioms stage_cap_fits
#print axioms ratio_iterate
#print axioms scale_from_first
#print axioms base2_clock
#print axioms validated_sign_same
end Root3391
