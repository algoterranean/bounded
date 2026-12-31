import Std
namespace Root3351
def base (n a : Nat) := n+24*a+2
def exponent (d:Nat) := 2*d+14

theorem base_ge (n a:Nat):2≤base n a := by unfold base; omega

theorem base_ge_original (n a:Nat):n+2≤base n a := by unfold base; omega

theorem base_ge_cutoff (n a:Nat):a≤base n a := by unfold base; omega

theorem h_le (d:Nat)(hd:1≤d):exponent d≤16*d := by unfold exponent; omega

theorem x_le_power {m d:Nat} (hm:2≤m)(hd:1≤d):m≤m^d := by
  simpa using (Nat.pow_le_pow_right (by omega : 0<m) hd)

theorem queryBudget (n a d T : Nat) (hd:1≤d) (ht:T≤(base n a)^d) :
    3000*(T+2)^2+10*base n a ≤ (base n a)^(exponent d) := by
  let m:=base n a
  let X:=m^d
  have hm:2≤m:=base_ge n a
  have hx:m≤X:=x_le_power hm hd
  have h1:T+2≤2*X := by change T≤X at ht;omega
  have h2:(T+2)^2≤(2*X)^2 := Nat.pow_le_pow_left h1 2
  have h3:3000*(T+2)^2≤3000*(2*X)^2 := Nat.mul_le_mul_left _ h2
  have hm2 : m≤X^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    have z : X*1≤X*X := Nat.mul_le_mul_left _ (by omega)
    simpa using Nat.le_trans hx (by simpa using z)
  have h4:3000*(2*X)^2=12000*X^2 := by rw [Nat.mul_pow,←Nat.mul_assoc]
  have h5:12010≤m^14 :=
    Nat.le_trans (by decide : 12010≤2^14) (Nat.pow_le_pow_left hm 14)
  have h6:12010*X^2≤m^14*X^2:=Nat.mul_le_mul_right _ h5
  have h7:X^2=m^(2*d) := by dsimp [X];rw [Nat.mul_comm 2 d,Nat.pow_mul]
  have h8:m^14*X^2=m^(exponent d) := by rw [h7,←Nat.pow_add];unfold exponent; rw [Nat.add_comm 14]
  change 3000*(T+2)^2+10*m≤m^(exponent d)
  rw [h4] at h3
  rw [←h8]
  have hmul : 10*m≤10*X^2 := Nat.mul_le_mul_left _ hm2
  omega

theorem payClock (n a d:Nat)(hd:1≤d):
    base n a ^ exponent d ≤ ((base n a)^d)^16 := by
  have h:=Nat.pow_le_pow_right (by have := base_ge n a;omega : 0<base n a) (h_le d hd)
  rw [Nat.mul_comm 16 d,Nat.pow_mul] at h
  exact h

/-- Padding adds a physical unary constant to the original base. -/
theorem base_absorb (n a:Nat):base n a≤(n+2)^(24*a+1) := by
  let b:=n+2
  have hb:2≤b:=by dsimp [b];omega
  have h:∀ j:Nat,b+j≤b^(j+1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ]
      have h1 : b^(j+1)*2 ≤ b^(j+1)*b := Nat.mul_le_mul_left _ hb
      omega
  have he:=h (24*a)
  unfold base
  dsimp [b] at he
  omega

theorem full_original_bound (n a h t:Nat)
    (ht:t≤400*(base n a ^ h+2)^2) (hh:1≤h):
    t≤(n+2)^((24*a+1)*(2*h+11)) := by
  let m:=base n a
  let C:=m^h
  have hm:2≤m :=base_ge n a
  have hc:m≤C :=x_le_power hm hh
  have h1:C+2≤2*C:=by omega
  have h2:(C+2)^2≤(2*C)^2:=Nat.pow_le_pow_left h1 2
  have h3:400*(C+2)^2≤400*(2*C)^2:=Nat.mul_le_mul_left _ h2
  have h4:(2*C)^2=4*C^2:=by rw [Nat.mul_pow]
  have h5:1600≤m^11:=Nat.le_trans (by decide :1600≤2^11) (Nat.pow_le_pow_left hm 11)
  have h6:1600*C^2≤m^11*C^2:=Nat.mul_le_mul_right _ h5
  have he:C^2=m^(2*h):=by dsimp [C];rw [Nat.mul_comm 2 h,Nat.pow_mul]
  have he':m^11*C^2=m^(2*h+11):=by rw [he,←Nat.pow_add,Nat.add_comm 11]
  rw [h4,←Nat.mul_assoc] at h3
  have h7:400*(C+2)^2≤m^(2*h+11):=Nat.le_trans h3 (he' ▸ h6)
  have h8:m^(2*h+11)≤((n+2)^(24*a+1))^(2*h+11):=Nat.pow_le_pow_left (base_absorb n a) _
  rw [←Nat.pow_mul] at h8
  exact Nat.le_trans ht (Nat.le_trans h7 h8)

def geo (m:Nat): Nat→Nat
  | 0=>0
  | h+1=>geo m h + m^h

theorem geoBound {m:Nat}(hm:2≤m)(h:Nat):geo m h≤m^h := by
  induction h with
  | zero => simp [geo]
  | succ h ih =>
    rw [geo,Nat.pow_succ]
    have hz : 2*m^h≤m*m^h := Nat.mul_le_mul_right _ hm
    rw [Nat.mul_comm m] at hz
    omega

theorem hBound {m:Nat}(hm:2≤m)(h:Nat):h+1≤m^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.pow_succ]
    have hz:m^h*2≤m^h*m := Nat.mul_le_mul_left _ hm
    omega

def watchTime (n a h:Nat) : Nat :=
  let m:=base n a
  let B:=m^h
  2*n+24*a+m+9+(3*m+4)*geo m h+5*h+
    (if h%2=0 then 3*B+5 else 0)+2*m+2+4*B+4

theorem watchTime_bound (n a h:Nat)(hh:1≤h):
    watchTime n a h≤400*(base n a ^ h+2)^2 := by
  let m:=base n a
  let B:=m^h
  have hm:2≤m:=base_ge n a
  have hb:m≤B:=x_le_power hm hh
  have hn:n+24*a≤B:=by dsimp [m,base] at hb;omega
  have hg:geo m h≤B:=geoBound hm h
  have he:h≤B:=by have := hBound hm h;omega
  have hp : (3*m+4)*geo m h≤(3*B+4)*B:=Nat.mul_le_mul (by omega) hg
  have hp2:(3*B+4)*B≤4*(B+2)^2:=by
    rw [Nat.pow_succ,Nat.pow_one]
    have x:(3*B+4)*B≤4*(B+2)*B:=Nat.mul_le_mul_right _ (by omega)
    have y:4*(B+2)*B≤4*(B+2)*(B+2):=Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans x (by simpa only [Nat.mul_assoc] using y)
  have hsq:B+2≤(B+2)^2:=by
    rw [Nat.pow_succ,Nat.pow_one]
    simpa using (Nat.mul_le_mul_left (B+2) (by omega:1≤B+2))
  change 2*n+24*a+m+9+(3*m+4)*geo m h+5*h+
    (if h%2=0 then 3*B+5 else 0)+2*m+2+4*B+4≤400*(B+2)^2
  split <;> omega

#print axioms geoBound
#print axioms hBound
#print axioms watchTime_bound
#print axioms base_ge
#print axioms base_ge_original
#print axioms base_ge_cutoff
#print axioms h_le
#print axioms queryBudget
#print axioms payClock
#print axioms base_absorb
#print axioms full_original_bound
end Root3351
