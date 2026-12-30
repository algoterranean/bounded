import Std
namespace D2762

def base (r:Nat):Nat := 2^r
def growth (C r:Nat):Nat := 2^(2^(base r ^ C))
def degree (r:Nat):Nat := growth 1 r

theorem base_ge_index (r:Nat):r≤base r:=by
  unfold base
  induction r with
  | zero=>decide
  | succ r ih=>
    rw [Nat.pow_succ]
    have hp:=Nat.two_pow_pos r
    omega

theorem square_le_exp_from (k:Nat):(k+4)^2≤2^(k+4):=by
  induction k with
  | zero=>decide
  | succ k ih=>
    let r:=k+4
    have hr:3≤r:=by omega
    have hmul: r*3≤r*r:=Nat.mul_le_mul_left _ hr
    have he:(r+1)^2≤2*r^2:=by
      rw [Nat.pow_succ,Nat.pow_one,Nat.pow_succ,Nat.pow_one,Nat.add_mul,Nat.mul_add,
        Nat.one_mul,Nat.mul_add,Nat.mul_one]
      omega
    calc
      (k+1+4)^2=(r+1)^2:=by rw [show k+1+4=r+1 by omega]
      _≤2*r^2:=he
      _≤2*2^r:=Nat.mul_le_mul_left _ ih
      _=2^r*2:=Nat.mul_comm _ _
      _=2^(r+1):=(Nat.pow_succ _ _).symm
      _=2^(k+1+4):=by rw [show k+1+4=r+1 by omega]

theorem base_pow_le_exp (C r:Nat) (hr:4≤r) (hC:C≤r) :
    base r ^ C≤2^(base r):=by
  have hs:r*r≤2^r:=by
    have h:=square_le_exp_from (r-4)
    simpa [show r-4+4=r by omega,Nat.pow_succ,Nat.pow_one] using h
  have hh:r*C≤2^r:=Nat.le_trans (Nat.mul_le_mul_left r hC) hs
  unfold base
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) hh

theorem degree_positive (r:Nat):0<degree r:=Nat.two_pow_pos _

-- Every retained polynomial overhead still stays in the family.
theorem growth_pow (C r k:Nat) (hC:1≤C) (hr:1≤r) (hk:k≤base r):
    growth C r ^ k≤growth (C+1) r:=by
  have hb:2≤base r:=by
    unfold base
    exact Nat.pow_le_pow_right (n:=2) (by decide) hr
  have hbm:base r≤base r^C:=by
    have he:=Nat.pow_le_pow_right (n:=base r) (by omega) hC
    simpa using he
  have h2:2≤base r := hb
  have hpos:1≤base r ^ C:=by
    exact Nat.pow_pos (by omega)
  have hbig: k≤2^(base r ^ C) := Nat.le_trans hk (Nat.le_trans hbm (base_ge_index _))
  have hmul:k*2^(base r^C)≤2^(base r^C)*2^(base r^C):=
    Nat.mul_le_mul_right _ hbig
  have hnext:base r^C+base r^C≤base r^(C+1):=by
    rw [Nat.pow_succ]
    have hh:=Nat.mul_le_mul_left (base r^C) hb
    omega
  unfold growth
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    2^(base r^C)*k=k*2^(base r^C):=Nat.mul_comm _ _
    _≤2^(base r^C)*2^(base r^C):=hmul
    _=2^(base r^C+base r^C):=by rw [Nat.pow_add]
    _≤2^(base r^(C+1)):=Nat.pow_le_pow_right (by decide) hnext

theorem timely_clock (C r n tau:Nat) (hr:4≤r) (hC:C≤r)
    (ht:tau≤growth C r):
    tau≤(n+2)^degree r:=by
  have hh:=base_pow_le_exp C r hr hC
  have hb:2^(base r^C)≤degree r:=by
    unfold degree growth
    rw [Nat.pow_one]
    exact Nat.pow_le_pow_right (by decide) hh
  have hpow:growth C r≤2^(degree r):=Nat.pow_le_pow_right (by decide) hb
  exact Nat.le_trans ht (Nat.le_trans hpow (Nat.pow_le_pow_left (by omega) _))

-- A capped clock uses d rows even if the bound (n+2)^d is
-- vastly larger than elapsed tau. No padding to the full bound.
def capped (n tau:Nat):Nat→Nat
  |0=>1
  |i+1=>min tau ((n+2)*capped n tau i)

theorem capped_exact (n tau j:Nat) (h:1≤tau):
    capped n tau j=min tau ((n+2)^j):=by
  induction j with
  | zero=>simp [capped,Nat.min_eq_right h]
  | succ j ih=>
    rw [capped,ih,Nat.pow_succ,Nat.mul_comm ((n+2)^j) (n+2)]
    by_cases hh:tau≤(n+2)^j
    · rw [Nat.min_eq_left hh]
      have ha:tau≤(n+2)*tau:=by
        have h1:=Nat.mul_le_mul_right tau (show 1≤n+2 by omega)
        simpa using h1
      have hb:tau≤(n+2)*(n+2)^j:=Nat.le_trans ha (Nat.mul_le_mul_left _ hh)
      rw [Nat.min_eq_left ha,Nat.min_eq_left hb]
    · have hle : (n+2)^j≤tau:=by omega
      rw [Nat.min_eq_right hle]

theorem actual_capped_terminal (C r n tau:Nat) (hr:4≤r) (hC:C≤r)
    (hpos:1≤tau) (ht:tau≤growth C r):
    capped n tau (degree r)=tau:=by
  rw [capped_exact _ _ _ hpos,Nat.min_eq_left (timely_clock C r n tau hr hC ht)]

#print axioms base_ge_index
#print axioms square_le_exp_from
#print axioms base_pow_le_exp
#print axioms growth_pow
#print axioms timely_clock
#print axioms capped_exact
#print axioms actual_capped_terminal
end D2762
