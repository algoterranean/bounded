import Std
namespace ATG.C2923

/-- Each cofinal polynomial stage has logarithmic code roster contained in
one fixed standard multiple of the original logarithmic roster. -/
theorem cofinal_log_bound (N p : Nat) :
    Nat.log2 ((N+2)^p+2) ≤ (p+2)*(Nat.log2 (N+2)+1) := by
  let B := N+2
  let h := B.log2+1
  have hb : B ≤ 2^h := Nat.le_of_lt ((Nat.log2_lt (by dsimp [B]; omega)).mp (by dsimp [h]; omega))
  have hb2 : 2 ≤ B := by dsimp [B]; omega
  have hp1 : 1 ≤ B^p := Nat.one_le_pow _ _ (by omega)
  have hpow : B^p ≤ 2^(h*p) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hb _
  have htwo : 2 ≤ 2^h := by
    exact Nat.le_trans hb2 hb
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt (by omega)).mpr
  change B^p+2 < 2^((p+2)*h+1)
  have h1 : B^p+2 ≤ B^p*4 := by omega
  have h2 : B^p*4 ≤ 2^(h*p)*4 := Nat.mul_le_mul_right 4 hpow
  have he : h*p+2 ≤ (p+2)*h := by
    have hp : 1 ≤ h := by dsimp [h]; omega
    calc
      h*p+2 ≤ h*p+2*h := by omega
      _ = p*h+2*h := congrArg (fun a : Nat => a+2*h) (Nat.mul_comm h p)
      _ = (p+2)*h := (Nat.add_mul p 2 h).symm
  have h3 : 2^(h*p)*4 = 2^(h*p+2) := by rw [Nat.pow_add]
  have h4 : 2^(h*p+2) ≤ 2^((p+2)*h) := Nat.pow_le_pow_right (by decide) he
  have h5 : 2^((p+2)*h) < 2^((p+2)*h+1) := by
    rw [Nat.pow_succ]; have : 0 < 2^((p+2)*h) := Nat.pow_pos (by decide)
    omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.le_of_eq h3) h4))) h5

/-- Once every short code has an omitted challenge in a cofinal record-cut,
no short code can satisfy a global (not merely window-local) Q-totality. -/
theorem global_code_exclusion {C X Z : Type}
    (size : C → Nat) (L : Nat) (Q : C → X → Z → Prop)
    (allowed : X → Prop) (rep : Z → Prop) (cap : Nat → Z → Prop)
    (cofinal : ∀ z, rep z → ∃ k, cap k z)
    (bad : ∀ c, (∃ k, size c ≤ k*L) →
      ∃ x, allowed x ∧ ∀ k z, cap k z → ¬ Q c x z)
    (c : C) (total : ∀ x, allowed x → ∃ z, rep z ∧ Q c x z) :
    ∀ k, k*L < size c := by
  intro k
  by_cases h : k*L < size c
  · exact h
  · obtain ⟨x,hx,hbad⟩ := bad c ⟨k,by omega⟩
    obtain ⟨z,hz,hq⟩ := total x hx
    obtain ⟨j,hj⟩ := cofinal z hz
    exact False.elim (hbad j z hj hq)

#print axioms cofinal_log_bound
#print axioms global_code_exclusion
end ATG.C2923
