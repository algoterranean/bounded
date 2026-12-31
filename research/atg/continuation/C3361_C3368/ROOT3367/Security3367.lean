import Std
namespace Root3367

theorem ell_le_two (l:Nat):l≤2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [Nat.pow_succ]
    have hp:0<2^l:=Nat.pow_pos (by decide)
    omega

/-- A polynomial-size historical Cook instance of seed length l^r with
    a fixed constant overhead can be bounded by 2^(C*l). -/
theorem cook_bound (l r s C:Nat)(hl:1≤l)(hC:1≤C) :
    C*(l^r+2)^s ≤ 2^((C+(r+2)*s)*l) := by
  have h0:l^r≤(2^l)^r:=Nat.pow_le_pow_left (ell_le_two l) r
  rw [←Nat.pow_mul] at h0
  have hp:0<2^(l*r):=Nat.pow_pos (by decide)
  have h1:l^r+2≤4*2^(l*r):=by omega
  have h2:4*2^(l*r)=2^(l*r+2):=by rw [Nat.pow_add];omega
  have h3:l*r+2≤(r+2)*l:=by rw [Nat.add_mul,Nat.mul_comm r];omega
  have h4:l^r+2≤2^((r+2)*l):=Nat.le_trans (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) h3)
  have h5:(l^r+2)^s≤2^(((r+2)*l)*s):=by
    have hh:=Nat.pow_le_pow_left h4 s
    rwa [←Nat.pow_mul] at hh
  have h6:C≤2^(C*l):=Nat.le_trans (ell_le_two C) (Nat.pow_le_pow_right (by decide) (by
    simpa using Nat.mul_le_mul_left C hl))
  have h7:=Nat.mul_le_mul h6 h5
  rw [←Nat.pow_add] at h7
  have he:C*l+(r+2)*l*s=(C+(r+2)*s)*l := by
    calc
      C*l+(r+2)*l*s = C*l+((r+2)*s)*l := by rw [Nat.mul_assoc,Nat.mul_comm l s,←Nat.mul_assoc]
      _ = (C+(r+2)*s)*l := (Nat.add_mul _ _ _).symm
  rw [he] at h7
  exact h7

/-- Canonical padding 2^l is independent of d and a once m=l^r
    has been chosen. The same uniform inverter caps at exponent l. -/
theorem padded_cap (l r s C:Nat)(hl:1≤l)(hc:1≤C) :
    (C*(l^r+2)^s + 24*2^l + 2)^l ≤
      2^((C+(r+2)*s+7)*l^2) := by
  let K:=C+(r+2)*s
  have hk:1≤K:=by dsimp [K];omega
  have a:C*(l^r+2)^s≤2^(K*l):=cook_bound l r s C hl hc
  have p:0<2^l:=Nat.pow_pos (by decide)
  have b:24*2^l+2≤32*2^l:=by omega
  have b':32*2^l=2^(l+5):=by rw [Nat.add_comm,Nat.pow_add]
  have hA:K*l≤(K+6)*l:=Nat.mul_le_mul_right _ (by omega)
  have hB:l+5≤(K+6)*l:=by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_right l hk
    simp only [Nat.one_mul] at this
    omega
  have a':C*(l^r+2)^s≤2^((K+6)*l):=Nat.le_trans a (Nat.pow_le_pow_right (by decide) hA)
  have b'':24*2^l+2≤2^((K+6)*l):=Nat.le_trans (b' ▸ b) (Nat.pow_le_pow_right (by decide) hB)
  have hN:(K+6)*l+1≤(K+7)*l:=by
    calc
      (K+6)*l+1≤(K+6)*l+l := Nat.add_le_add_left hl _
      _ = ((K+6)+1)*l := by simpa using (Nat.add_mul (K+6) 1 l).symm
      _ = (K+7)*l := rfl
  have hP:2^((K+6)*l+1)≤2^((K+7)*l):=Nat.pow_le_pow_right (by decide) hN
  rw [Nat.pow_succ] at hP
  have hsum:C*(l^r+2)^s+24*2^l+2≤2^((K+7)*l):=by omega
  have z:=Nat.pow_le_pow_left hsum l
  rw [←Nat.pow_mul, Nat.mul_assoc, ←Nat.pow_two] at z
  exact z

theorem eventual_cubic_dominates (l C:Nat)(h:C≤l) :
    2^(C*l^2)≤2^(l^3) := by
  have hh:C*l^2≤l*l^2:=Nat.mul_le_mul_right _ h
  have he:l*l^2=l^3:=by
    calc
      l*l^2=l^2*l:=Nat.mul_comm _ _
      _=l^3:=(Nat.pow_succ l 2).symm
  exact Nat.pow_le_pow_right (by decide) (he ▸ hh)

#print axioms ell_le_two
#print axioms cook_bound
#print axioms padded_cap
#print axioms eventual_cubic_dominates
end Root3367
