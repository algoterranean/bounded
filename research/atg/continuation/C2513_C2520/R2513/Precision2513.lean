import Std
namespace ATG.Precision2513
/-- The exact weighted amplified scalar. No SAT-hardness premise. -/
theorem weight_expand (p q k j : Nat) :
    (p*q^2)^k*p^j=p^(k+j)*q^(2*k) := by
  rw [Nat.mul_pow,←Nat.pow_mul, Nat.pow_add]
  ac_rfl

theorem insufficient_power (p q k j : Nat) (hp : 1<p)
    (cop : p.Coprime q) (hj:j<k) : ¬ p^(2*k) ∣ (p*q^2)^k*p^j := by
  intro h
  rw [weight_expand] at h
  have c : (p^(2*k)).Coprime (q^(2*k)) := (cop.pow_left (2*k)).pow_right (2*k)
  have hd : p^(2*k) ∣ p^(k+j) := c.dvd_of_dvd_mul_right h
  have hle:=Nat.le_of_dvd (Nat.pow_pos (by omega : 0<p)) hd
  have hlt:=Nat.pow_lt_pow_right hp (by omega : k+j<2*k)
  omega

theorem sufficient_power (p q k : Nat) :
    p^(2*k) ∣ (p*q^2)^k*p^k := by
  rw [weight_expand,show k+k=2*k by omega]
  exact ⟨q^(2*k),rfl⟩

theorem hidden_at_other (p q k : Nat) : q^(2*k) ∣ (p*q^2)^k := by
  rw [Nat.mul_pow,←Nat.pow_mul]
  exact ⟨p^k,Nat.mul_comm _ _⟩

theorem lower_own_hidden (p q k : Nat) : p^k ∣ (p*q^2)^k := by
  rw [Nat.mul_pow]
  exact ⟨(q^2)^k,rfl⟩

theorem exact_two_places (k : Nat) (hk:0<k) :
    (¬ 2^(2*k) ∣ 18^k) ∧ 3^(2*k) ∣ 18^k ∧
    (¬ 3^(2*k) ∣ 12^k) ∧ 2^(2*k) ∣ 12^k := by
  have h2:=insufficient_power 2 3 k 0 (by decide) (by decide) hk
  have h3:=insufficient_power 3 2 k 0 (by decide) (by decide) hk
  exact ⟨by simpa using h2,hidden_at_other 2 3 k,by simpa using h3,hidden_at_other 3 2 k⟩

theorem exact_height (k : Nat) (hk : 0<k) : 18^k < 2^(2*k)*3^(2*k) := by
  rw [←Nat.mul_pow, Nat.pow_mul]
  -- (2*3)^(2*k) = 36^k
  exact Nat.pow_lt_pow_left (by decide : 18<36) (by omega)

#print axioms weight_expand
#print axioms insufficient_power
#print axioms sufficient_power
#print axioms hidden_at_other
#print axioms lower_own_hidden
#print axioms exact_two_places
#print axioms exact_height
end ATG.Precision2513
