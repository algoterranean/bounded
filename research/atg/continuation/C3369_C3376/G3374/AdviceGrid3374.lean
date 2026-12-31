import Std
namespace AdviceGrid3374

def target (n L : Nat) : Nat := L + ((n % 24 + 24 - L % 24) % 24)

theorem target_congruent (n L : Nat) : target n L % 24 = n % 24 := by
  unfold target
  omega

theorem target_bounds (n L : Nat) : L ≤ target n L ∧ target n L ≤ L+23 := by
  unfold target
  omega

theorem target_pad (n L : Nat) (h : n≤L) :
    ∃ p, target n L = n+24*p := by
  have hc:=target_congruent n L
  have hb: n≤target n L:=Nat.le_trans h (target_bounds n L).1
  refine ⟨(target n L-n)/24,?_⟩
  omega

theorem power_grid_cover (a k n : Nat) (ha:1≤a) (hk:1≤k) (hn:n≤a^k) :
    ∃ j, 1≤j ∧ j≤k ∧ n≤a^j ∧ a^j≤a*(n+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k=0
      · subst k
        refine ⟨1,by decide,by decide,hn,?_⟩
        simp only [Nat.pow_one]
        exact Nat.le_mul_of_pos_right a (Nat.succ_pos n)
      · have hkp : 1≤k := by omega
        by_cases hsmall : n≤a^k
        · obtain ⟨j,hj,hjk,hjn,hjb⟩:=ih hkp hsmall
          exact ⟨j,hj,by omega,hjn,hjb⟩
        · refine ⟨k+1,by omega,by omega,hn,?_⟩
          rw [Nat.pow_succ,Nat.mul_comm (a^k) a]
          exact Nat.mul_le_mul_left a (by omega)

theorem sparse_grid_targets (a k n : Nat) (ha:1≤a) (hk:1≤k) (hn:n≤a^k) :
    ∃ j p, 1≤j ∧ j≤k ∧ target n (a^j)=n+24*p ∧
      target n (a^j)≤a*(n+1)+23 ∧ target n (a^j)≤a^k+23 := by
  obtain ⟨j,hj,hjk,hjn,hjb⟩:=power_grid_cover a k n ha hk hn
  obtain ⟨p,hp⟩:=target_pad n (a^j) hjn
  have hb:= (target_bounds n (a^j)).2
  have hpow:=Nat.pow_le_pow_right ha hjk
  exact ⟨j,p,hj,hjk,hp,by omega,by omega⟩

theorem target_in_robust_window (a k j n : Nat) (ha:25≤a)
    (hj:1≤j) (hjk:j≤k) :
    a≤target n (a^j) ∧ target n (a^j)≤a^(k+1) := by
  have ha1:1≤a:=by omega
  have hlow:a≤a^j:=by
    have hh:=Nat.pow_le_pow_right ha1 hj
    simpa using hh
  have hpow:=Nat.pow_le_pow_right ha1 hjk
  have hk:1≤k:=Nat.le_trans hj hjk
  have hlarge:a≤a^k:=by
    have hh:=Nat.pow_le_pow_right ha1 hk
    simpa using hh
  have hmul : a^k*25≤a^k*a:=Nat.mul_le_mul_left _ ha
  have h2 : a^k+23≤a^k*25:=by omega
  rw [Nat.pow_succ]
  exact ⟨Nat.le_trans hlow (target_bounds n _).1,
    Nat.le_trans (by have hh: target n (a^j)≤a^j+23:=(target_bounds n _).2; omega)
      (Nat.le_trans h2 hmul)⟩

theorem bundle_budget (count per overhead a : Nat)
    (h1: count*per≤a) (h2:overhead≤a) :
    count*per+overhead≤2*a := by omega

theorem hardwire_window_runtime (a n K C t : Nat) (ha:2≤a)
    (hlen:K≤a*(n+1)+23) (ht:t≤(K+a+2)^C) :
    t≤(a+n+26)^(2*C) := by
  have h1:a*(n+1)+(a+25)≤(a+n+26)*(a+n+26) := by
    have hA : a*(n+1)≤a*(a+n+26):=Nat.mul_le_mul_left a (by omega)
    have hB : a*(a+n+26)+(a+25)≤(a+1)*(a+n+26):=by
      rw [Nat.add_mul]; simp; omega
    have hC : (a+1)*(a+n+26)≤(a+n+26)*(a+n+26):=Nat.mul_le_mul_right _ (by omega)
    omega
  have hlen2:K+a+2≤(a+n+26)^2:=by rw [Nat.pow_two]; omega
  have hmono:=Nat.pow_le_pow_left hlen2 C
  rw [Nat.pow_mul]
  exact Nat.le_trans ht hmono

#print axioms target_congruent
#print axioms target_bounds
#print axioms target_pad
#print axioms power_grid_cover
#print axioms sparse_grid_targets
#print axioms target_in_robust_window
#print axioms bundle_budget
#print axioms hardwire_window_runtime
end AdviceGrid3374
