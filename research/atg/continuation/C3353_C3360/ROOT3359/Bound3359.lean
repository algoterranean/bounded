import Std
namespace Root3359

def m (l r : Nat) := l^r
def b (l r a : Nat) := m l r + 24*a + 2
def cap (l r a d : Nat) := b l r a ^ d

theorem pos_le_two_pow (l:Nat) : l≤2^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    rw [Nat.pow_succ]
    have hp:0<2^l:=Nat.pow_pos (by decide)
    omega

theorem base_bound {l r a:Nat} (hl:1≤l) (hr:1≤r)
    (ha:a+2≤2^l) : b l r a≤2^((r+6)*l) := by
  have h1:l^r≤(2^l)^r:=Nat.pow_le_pow_left (pos_le_two_pow l) r
  rw [←Nat.pow_mul] at h1
  have h2:24*a+2≤32*(a+2):=by omega
  have h3:32*(a+2)≤32*2^l:=Nat.mul_le_mul_left _ ha
  have h4:32*2^l=2^(l+5):=by rw [Nat.add_comm,Nat.pow_add]
  have h5:l*r≤(r+5)*l:=by rw [Nat.add_mul,Nat.mul_comm r l];omega
  have h6:l+5≤(r+5)*l:=by
    rw [Nat.add_mul]
    have hrl:l≤r*l:=by simpa using Nat.mul_le_mul_right l hr
    omega
  have h7:2^(l*r)≤2^((r+5)*l):=Nat.pow_le_pow_right (by decide) h5
  have h8:2^(l+5)≤2^((r+5)*l):=Nat.pow_le_pow_right (by decide) h6
  have h9:l^r≤2^((r+5)*l):=Nat.le_trans h1 h7
  have h10:24*a+2≤2^((r+5)*l):=Nat.le_trans (Nat.le_trans h2 (h4 ▸ h3)) h8
  have h11: (r+5)*l+1≤(r+6)*l:=by rw [Nat.add_mul,Nat.add_mul];omega
  have h12:2^((r+5)*l+1)≤2^((r+6)*l):=Nat.pow_le_pow_right (by decide) h11
  rw [Nat.pow_succ] at h12
  unfold b m
  omega

theorem cap_bound {l r a d:Nat}(hl:1≤l)(hr:1≤r)
    (ha:a+2≤2^l)(hd:d≤l) : cap l r a d≤2^((r+6)*l^2) := by
  have h:=Nat.pow_le_pow_left (base_bound hl hr ha) d
  rw [←Nat.pow_mul] at h
  have hle:((r+6)*l)*d≤(r+6)*l^2:=by
    rw [Nat.mul_assoc,Nat.pow_succ,Nat.pow_one]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  exact Nat.le_trans h (Nat.pow_le_pow_right (by decide) hle)

theorem cap_ge_base {l r a d:Nat} (hd:1≤d) : b l r a≤cap l r a d := by
  have hb:0<b l r a:=by unfold b;omega
  unfold cap
  simpa using Nat.pow_le_pow_right hb hd

theorem simulation_budget {l r a d c:Nat}(hl:1≤l)(hr:1≤r)
    (ha:a+2≤2^l)(hd:d≤l)(hp:1≤d) :
    (4*cap l r a d)^c≤2^(((r+8)*c)*l^2) := by
  have h:=cap_bound hl hr ha hd
  have h1:4*cap l r a d≤4*2^((r+6)*l^2):=Nat.mul_le_mul_left _ h
  have h2:4*2^((r+6)*l^2)=2^((r+6)*l^2+2):=by
    rw [Nat.pow_add];omega
  have hsq:1≤l^2:=Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have h3:(r+6)*l^2+2≤(r+8)*l^2:=by rw [Nat.add_mul,Nat.add_mul];omega
  have h4:4*cap l r a d≤2^((r+8)*l^2):=Nat.le_trans (h2 ▸ h1) (Nat.pow_le_pow_right (by decide) h3)
  have h5:=Nat.pow_le_pow_left h4 c
  rw [←Nat.pow_mul] at h5
  rw [Nat.mul_assoc,Nat.mul_comm (l^2) c,←Nat.mul_assoc] at h5
  exact h5

theorem search_budget {l r a d c:Nat}(hl:1≤l)(hr:2≤r)
    (ha:a+2≤2^l)(hd:d≤l)(hp:1≤d) :
    2^(2*m l r+2)*(4*cap l r a d)^c≤2^((4+(r+8)*c)*m l r) := by
  have h:=simulation_budget (l:=l) (r:=r) (a:=a) (d:=d) (c:=c) hl (by omega) ha hd hp
  have h1:=Nat.mul_le_mul_left (2^(2*m l r+2)) h
  rw [←Nat.pow_add] at h1
  have hm:1≤m l r:=by unfold m;exact Nat.succ_le_of_lt (Nat.pow_pos (by omega))
  have h2:l^2≤m l r:=Nat.pow_le_pow_right (by omega) hr
  have h3:((r+8)*c)*l^2≤((r+8)*c)*m l r:=Nat.mul_le_mul_left _ h2
  have h4:2*m l r+2+((r+8)*c)*l^2≤(4+(r+8)*c)*m l r:=by
    calc
      2*m l r+2+((r+8)*c)*l^2 ≤ 4*m l r+((r+8)*c)*m l r := Nat.add_le_add (by omega) h3
      _ = (4+(r+8)*c)*m l r := (Nat.add_mul 4 ((r+8)*c) (m l r)).symm
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h4)

#print axioms pos_le_two_pow
#print axioms base_bound
#print axioms cap_bound
#print axioms cap_ge_base
#print axioms simulation_budget
#print axioms search_budget
end Root3359
