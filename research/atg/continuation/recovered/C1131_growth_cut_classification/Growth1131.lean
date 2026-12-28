import Lean
namespace Growth1131

def iter (f : Nat→Nat) : Nat→Nat→Nat
 | 0,x=>x
 | k+1,x=>f (iter f k x)
theorem iter_add (f : Nat→Nat) (r k x : Nat) :
    iter f (r+k) x=iter f k (iter f r x) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [Nat.add_succ,iter,ih]
theorem iter_mono (f : Nat→Nat) (hf:∀ x y,x≤y→f x≤f y) (k x y : Nat) (h:x≤y) :
    iter f k x≤iter f k y := by
  induction k with
  | zero=>exact h
  | succ k ih=>exact hf _ _ ih

theorem iter_sq_lower (f : Nat→Nat) (hf:∀ x,x^2≤f x) (r d : Nat) :
    d^(2^r)≤iter f r d := by
  induction r with
  | zero=>simp [iter]
  | succ r ih =>
    have h:=Nat.pow_le_pow_left ih 2
    rw [←Nat.pow_mul,←Nat.pow_succ] at h
    exact Nat.le_trans h (hf _)

def H (t : Nat→Nat) (a C x : Nat) : Nat := (x+t x+a+2)^C
theorem H_mono (t : Nat→Nat) (a C : Nat) (ht:∀ x y,x≤y→t x≤t y) :
    ∀ x y,x≤y→H t a C x≤H t a C y := by
  intro x y h
  apply Nat.pow_le_pow_left
  have ht':=ht x y h
  omega
theorem H_sq (t : Nat→Nat) (a C : Nat) (hc:2≤C) (x : Nat) :
    x^2≤H t a C x := by
  have h1:=Nat.pow_le_pow_left (show x≤x+t x+a+2 by omega) 2
  have h2:=Nat.pow_le_pow_right (show 0<x+t x+a+2 by omega) hc
  exact Nat.le_trans h1 h2

theorem addTwo_le_twoPow (d : Nat) (hd:2≤d) : d+2≤2^d := by
  induction d with
  | zero=>omega
  | succ d ih =>
    by_cases h:d=1
    · subst d;decide
    · have h':2≤d:=by omega
      have hp:=ih h'
      rw [Nat.pow_succ]
      omega

-- Physical time bounds at all input lengths up to an orbit endpoint
-- imply a simple power envelope with the *same* degree d.
theorem H_power_envelope (t : Nat→Nat) (a C d x : Nat)
    (hc:2≤C) (hd:2≤d) (hx:2≤x) (ha:a≤x)
    (ht:t x≤(x+2)^d) :
    H t a C x+2≤(x+2)^((2*C+1)*d) := by
  let b:=x+2
  have hb:4≤b:=by dsimp [b];omega
  have hp:b^2≤b^d:=Nat.pow_le_pow_right (by omega) hd
  have hsmall:x+a+2≤b^2:=by
    have hmul:=Nat.mul_le_mul_right b (show 2≤b by omega)
    rw [Nat.pow_succ,Nat.pow_one] at *
    dsimp [b] at *
    omega
  have hbig:x+t x+a+2≤2*b^d:=by dsimp [b] at *;omega
  have htwo:2≤b^d:=by
    have h1:=Nat.pow_le_pow_right (show 0<b by omega) (show 1≤d by omega)
    rw [Nat.pow_one] at h1
    omega
  have hpow:2*b^d≤b^(2*d):=by
    have h:=Nat.mul_le_mul_right (b^d) htwo
    simpa [Nat.pow_mul,Nat.pow_succ,Nat.pow_one,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
  have h1:H t a C x≤b^(2*d*C):=by
    unfold H
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans hbig hpow) C
  have hpos:1≤b^(2*d*C):=Nat.pow_pos (by omega)
  have h2:b^(2*d*C)+2≤b^(2*d*C+1):=by
    rw [Nat.pow_succ]
    have h:=Nat.mul_le_mul_left (b^(2*d*C)) (show 4≤b by omega)
    omega
  have h3:2*d*C+1≤(2*C+1)*d:=by
    rw [Nat.add_mul,Nat.one_mul,show 2*d*C=2*C*d by ac_rfl]
    omega
  exact Nat.le_trans (Nat.le_trans (by omega) h2) (Nat.pow_le_pow_right (by omega) h3)

-- An arbitrary bounded finite orbit whose step exponent is bounded
-- by K has a global envelope with exponent K^i.
theorem orbit_envelope (f : Nat→Nat) (d K L : Nat)
    (hstep:∀ i<L,iter f (i+1) d+2≤(iter f i d+2)^K) :
    iter f L d+2≤(d+2)^(K^L) := by
  induction L with
  | zero=>simp [iter]
  | succ L ih =>
    have hold:=ih (fun i hi=>hstep i (by omega))
    have hm:=Nat.pow_le_pow_left hold K
    rw [←Nat.pow_mul,←Nat.pow_succ] at hm
    exact Nat.le_trans (hstep L (by omega)) hm

-- Convert an exact degree bound on an orbit to an exponential
-- upper bound after reparameterizing by a larger polynomial scale.
theorem orbit_to_exponential (t f : Nat→Nat) (d D L : Nat)
    (hd:2≤d) (hD:D^L≤d)
    (hstep:∀ i<L,iter f (i+1) d+2≤(iter f i d+2)^(D*d))
    (ht:t (iter f L d)≤(iter f L d+2)^d) :
    t (iter f L d)≤2^(d^(L+3)) := by
  have he:=orbit_envelope f d (D*d) L hstep
  have hp:=Nat.pow_le_pow_left he d
  rw [←Nat.pow_mul] at hp
  have hbase:=Nat.pow_le_pow_left (addTwo_le_twoPow d hd) ((D*d)^L*d)
  rw [←Nat.pow_mul] at hbase
  have hexp:d*((D*d)^L*d)≤d^(L+3):=by
    rw [Nat.mul_pow]
    have h:=Nat.mul_le_mul_right (d^(L+2)) hD
    have hleft:d*(D^L*d^L*d)=D^L*d^(L+2):=by
      rw [Nat.pow_succ,Nat.pow_succ];ac_rfl
    rw [hleft]
    have he:d*d^(L+2)=d^(L+3):=by rw [Nat.pow_succ d (L+2),Nat.mul_comm d (d^(L+2))]
    rw [he] at h
    exact h
  exact Nat.le_trans ht (Nat.le_trans hp (Nat.le_trans hbase (Nat.pow_le_pow_right (by decide) hexp)))

theorem growth_window_from_degree_window (t f : Nat→Nat) (d D r k : Nat)
    (hd:2≤d) (hD:D^(r+k)≤d)
    (hB:r+k+3≤2^r)
    (hmono:∀ x y,x≤y→f x≤f y)
    (htmono:∀ x y,x≤y→t x≤t y)
    (hsq:∀ x,x^2≤f x)
    (hstep:∀ i<r+k,iter f (i+1) d+2≤(iter f i d+2)^(D*d))
    (ht:t (iter f (r+k) d)≤(iter f (r+k) d+2)^d) :
    t (iter f k (d^(2^r)))≤2^(d^(2^r)) := by
  have hbase:=iter_sq_lower f hsq r d
  have hnext:=iter_mono f hmono k _ _ hbase
  rw [←iter_add] at hnext
  have htime:=htmono _ _ hnext
  have hbound:=orbit_to_exponential t f d D (r+k) hd hD hstep ht
  exact Nat.le_trans htime (Nat.le_trans hbound (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by omega) hB)))

-- All exact clocks follow from the coarse window bound, even
-- on the shortest permitted input n=0.
theorem coarse_to_clock (τ d n : Nat) (h:τ≤2^d) : τ≤(n+2)^d :=
  Nat.le_trans h (Nat.pow_le_pow_left (by omega) d)

-- Fixed-tier exponential coordinates, including their exact tower
-- anchor and the domination of finite polynomial overhead.
def E (j x : Nat) : Nat := iter (fun v=>2^v) j x
def tower (j : Nat) := E j 1
theorem E_add (j k x : Nat) : E (j+k) x=E k (E j x) := by
  unfold E
  exact iter_add _ _ _ _
theorem E_succ (j x : Nat) : E (j+1) x=2^(E j x) := rfl
theorem E_zero (x : Nat) : E 0 x=x := rfl
theorem E_mono (j x y : Nat) (h:x≤y) : E j x≤E j y :=
  iter_mono _ (fun _ _ h=>Nat.pow_le_pow_right (by decide) h) j x y h
theorem E_pos (j x : Nat) (hx:0<x) : 0<E j x := by
  cases j with
  | zero=>exact hx
  | succ j=>exact Nat.two_pow_pos _
theorem tower_anchor (j : Nat) : tower (2*j)=E j (tower j) := by
  unfold tower
  rw [show 2*j=j+j by omega,E_add]
theorem tower_wall (j : Nat) : tower (2*j+1)=2^(tower (2*j)) := rfl
theorem tower_envelope_below_wall (j y : Nat) (h:y≤tower (j+1)) :
    E j y≤tower (2*j+1) := by
  have :=E_mono j _ _ h
  have he:E j (tower (j+1))=tower (2*j+1):=by
    unfold tower
    rw [←E_add]
    congr 1;omega
  rw [he] at this
  exact this

-- Uniform power stretching at a fixed exponential tier.
theorem mul_le_pow (z c : Nat) (hz:2≤z) (hc:1≤c) : c*z≤z^c := by
  induction c with
  | zero=>omega
  | succ c ih =>
    by_cases he:c=0
    · subst c;simp
    · have hp:=ih (by omega)
      have h1:z≤z^c:=by
        have h:=Nat.pow_le_pow_right (show 0<z by omega) (show 1≤c by omega)
        simpa using h
      have htwo:=Nat.mul_le_mul_right (z^c) hz
      rw [Nat.pow_succ,Nat.succ_mul]
      rw [Nat.mul_comm (z^c) z]
      omega

theorem E_mul_ge_pow (j v c : Nat) (hj:1≤j) (hv:1≤v) (hc:1≤c) :
    (E j v)^c≤E j (c*v) := by
  induction j with
  | zero=>omega
  | succ j ih =>
    cases j with
    | zero=>rw [E_succ,E_succ,E_zero,E_zero,←Nat.pow_mul,Nat.mul_comm v c]; exact Nat.le_refl _
    | succ j =>
      have h:=ih (by omega)
      have hb:2≤E (j+1) v:=by
        rw [E_succ]
        have hp:=E_pos j v (by omega)
        exact Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 1≤E j v by omega)
      have hlin:c*E (j+1) v≤(E (j+1) v)^c:=mul_le_pow _ _ hb hc
      rw [E_succ,E_succ,←Nat.pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.mul_comm]
      exact Nat.le_trans hlin h

-- Fixed-tier overhead envelope: in logarithmic coordinates each
-- polynomially padded runtime step costs at most a cube.
theorem tier_padding_absorb (j v C : Nat) (hj:1≤j) (hv:3*C≤v)
    (hc:1≤C) :
    (E j (v^2))^(3*C)≤E j (v^3) := by
  have h:=E_mul_ge_pow j (v^2) (3*C) hj (by
    have :=Nat.pow_pos (a:=v) (n:=2) (by omega);omega) (by omega)
  have hm:3*C*v^2≤v^3:=by
    have :=Nat.mul_le_mul_right (v^2) hv
    rwa [show v*v^2=v^3 by rw [Nat.pow_succ v 2,Nat.mul_comm v (v^2)]] at this
  exact Nat.le_trans h (E_mono j _ _ hm)

-- For k stages whose log-coordinate growth is bounded by cubing,
-- the fixed tier remains below its next exponential wall provided
-- the initial coordinate's finite power has not reached 2^v.
theorem cubic_orbit (f : Nat→Nat) (v k : Nat)
    (h:∀ i<k,iter f (i+1) v≤(iter f i v)^3) :
    iter f k v≤v^(3^k) := by
  induction k with
  | zero=>simp [iter]
  | succ k ih =>
    have hm:=Nat.pow_le_pow_left (ih (fun i hi=>h i (by omega))) 3
    rw [←Nat.pow_mul,←Nat.pow_succ] at hm
    exact Nat.le_trans (h k (by omega)) hm

theorem tier_cubic_wall (f : Nat→Nat) (j k : Nat)
    (h:∀ i<k,iter f (i+1) (tower j)≤(iter f i (tower j))^3)
    (hp:(tower j)^(3^k)≤2^(tower j)) :
    E j (iter f k (tower j))≤tower (2*j+1) := by
  have h1:=cubic_orbit f _ _ h
  exact tower_envelope_below_wall j _ (Nat.le_trans h1 hp)

-- Discrete ceiling-log Galois connection, so no real-log rounding
-- or enormous integers need be simulated in the proof of the tier bound.
def clog (n : Nat) := if n≤1 then 0 else (n-1).log2+1
theorem clog_le_iff (n k : Nat) : clog n≤k ↔ n≤2^k := by
  by_cases hn:n≤1
  · simp [clog,hn,show n≤2^k by have :=Nat.two_pow_pos k;omega]
  · have hx:n-1≠0:=by omega
    have hh:=(Nat.log2_eq_iff hx).mp (rfl : (n-1).log2=(n-1).log2)
    rw [clog,if_neg hn]
    constructor
    · intro h
      have hp:=Nat.pow_le_pow_right (by decide : 0<(2:Nat)) h
      omega
    · intro h
      by_cases hk:(n-1).log2+1≤k
      · exact hk
      · have hp:=Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show k≤(n-1).log2 by omega)
        omega

def L (j x : Nat) := iter clog j x
theorem L_succ (j x : Nat) : L (j+1) x=clog (L j x) := rfl
theorem L_zero (x : Nat) : L 0 x=x := rfl
theorem L_le_E (j n x : Nat) : L j n≤x ↔ n≤E j x := by
  induction j generalizing x with
  | zero=>rfl
  | succ j ih =>
    rw [L_succ,clog_le_iff,ih]
    have h:E j (2^x)=E (j+1) x:=by
      rw [show 2^x=E 1 x by rfl,←E_add,Nat.add_comm]
    rw [h]

theorem E_strict (j x y : Nat) (h:x<y) : E j x<E j y := by
  induction j with
  | zero=>exact h
  | succ j ih=>rw [E_succ,E_succ];exact Nat.pow_lt_pow_right (by decide) ih

theorem L_E_inverse (j x : Nat) : L j (E j x)=x := by
  have hlo:L j (E j x)≤x:=(L_le_E _ _ _).mpr (Nat.le_refl _)
  have hh:E j x≤E j (L j (E j x)):=(L_le_E _ _ _).mp (Nat.le_refl _)
  by_cases he:x≤L j (E j x)
  · omega
  · have h:=E_strict j (L j (E j x)) x (by omega)
    omega

def G (j n : Nat) : Nat := E j ((L j n)^2)
theorem tier_coordinate (j n y : Nat) (h:n≤E j y) :
    G j n≤E j (y^2) := by
  have :=(L_le_E j n y).mpr h
  exact E_mono _ _ _ (Nat.pow_le_pow_left this _)

theorem tier_mono_in_height (j n : Nat) (hu:2≤L (j+1) n) :
    G j n≤G (j+1) n := by
  let u:=L (j+1) n
  have h1:L j n≤2^u:=(clog_le_iff _ _).mp (Nat.le_refl _)
  have h2:=Nat.pow_le_pow_left h1 2
  have h3:2*u≤u^2:=by
    have h:=Nat.mul_le_mul_right u hu
    rw [Nat.pow_succ,Nat.pow_one]
    exact h
  unfold G
  change E j ((L j n)^2)≤E (j+1) (u^2)
  have h4:E j ((L j n)^2)≤E j ((2^u)^2):=E_mono _ _ _ h2
  have h5:E j ((2^u)^2)=E (j+1) (2*u):=by
    rw [←Nat.pow_mul,Nat.mul_comm u 2,show 2^(2*u)=E 1 (2*u) by rfl,←E_add,Nat.add_comm]
  rw [h5] at h4
  exact Nat.le_trans h4 (E_mono _ _ _ h3)

-- One extra log tier dominates any fixed earlier exponent once
-- the deeper coordinate has crossed that exponent.
theorem extra_tier_dominates (j n c : Nat) (hu:c≤L (j+1) n) :
    E j ((L j n)^c)≤G (j+1) n := by
  let u:=L (j+1) n
  have h1:L j n≤2^u:=(clog_le_iff _ _).mp (Nat.le_refl _)
  have h2:=Nat.pow_le_pow_left h1 c
  have h3:u*c≤u^2:=by
    have h:=Nat.mul_le_mul_left u hu
    rw [Nat.pow_succ,Nat.pow_one]
    exact h
  have h4:=E_mono j _ _ h2
  rw [←Nat.pow_mul,show 2^(u*c)=E 1 (u*c) by rfl,←E_add,Nat.add_comm 1 j] at h4
  exact Nat.le_trans h4 (E_mono _ _ _ h3)

theorem tower_anchor_coordinate (j : Nat) : L j (tower (2*j))=tower j := by
  rw [tower_anchor,L_E_inverse]

theorem two_pow_gt (x : Nat) : x<2^x := by
  induction x with
  | zero=>decide
  | succ x ih=>
    rw [Nat.pow_succ]
    have :=Nat.two_pow_pos x
    omega

theorem tier_stage_bound (t : Nat→Nat) (a C j n v : Nat)
    (hj:1≤j) (hc:1≤C) (hv:3*C≤v)
    (ha:a+2≤n) (hn:n≤E j v) (ht:t n≤G j n) :
    H t a C n≤E j (v^3) := by
  let Y:=E j (v^2)
  have hV:v≤v^2:=by
    have h:=Nat.mul_le_mul_left v (show 1≤v by omega)
    simpa [Nat.pow_succ] using h
  have hnY:n≤Y:=Nat.le_trans hn (E_mono _ _ _ hV)
  have htY:t n≤Y:=Nat.le_trans ht (tier_coordinate j n v hn)
  have hy:2≤Y:=by omega
  have h1:n+t n+a+2≤3*Y:=by omega
  have h2:3*Y≤Y^3:=by
    have hh:3≤Y^2:=by
      have hh:=Nat.pow_le_pow_left hy 2
      omega
    have h:=Nat.mul_le_mul_right Y hh
    rwa [show Y^2*Y=Y^3 by rw [Nat.pow_succ Y 2]] at h
  have h3:=Nat.pow_le_pow_left (Nat.le_trans h1 h2) C
  change H t a C n≤E j (v^3)
  have hh:(Y^3)^C=Y^(3*C):=by rw [Nat.pow_mul]
  rw [hh] at h3
  exact Nat.le_trans h3 (tier_padding_absorb j v C hj hv hc)

theorem H_expansive (t : Nat→Nat) (a C x : Nat) (hc:1≤C) :
    x≤H t a C x := by
  have h:=Nat.pow_le_pow_right (show 0<x+t x+a+2 by omega) hc
  rw [Nat.pow_one] at h
  exact Nat.le_trans (by omega) h

theorem iter_nondecreasing (f : Nat→Nat) (hf:∀ x,x≤f x) (d i k : Nat) (h:i≤k) :
    iter f i d≤iter f k d := by
  induction k with
  | zero =>
    have hi:i=0:=by omega
    subst i
    exact Nat.le_refl _
  | succ k ih=>
    by_cases he:i=k+1
    · subst i;exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (hf _)

theorem exact_prefix_to_coarse (t : Nat→Nat) (a C d r k : Nat)
    (hc:2≤C) (hd:2≤d) (ha:a≤d)
    (hD:(2*C+1)^(r+k)≤d) (hB:r+k+3≤2^r)
    (hm:∀ x y,x≤y→t x≤t y)
    (hgood:∀ n≤iter (H t a C) (r+k) d,t n≤(n+2)^d) :
    t (iter (H t a C) k (d^(2^r)))≤2^(d^(2^r)) := by
  apply growth_window_from_degree_window t (H t a C) d (2*C+1) r k hd hD hB
    (H_mono t a C hm) hm (H_sq t a C hc)
  · intro i hi
    have hstart:d≤iter (H t a C) i d:=iter_nondecreasing _ (fun x=>H_expansive t a C x (by omega)) d 0 i (by omega)
    have hend:iter (H t a C) i d≤iter (H t a C) (r+k) d:=
      iter_nondecreasing _ (fun x=>H_expansive t a C x (by omega)) d i (r+k) (by omega)
    exact H_power_envelope t a C d _ hc hd (by omega) (by omega) (hgood _ hend)
  · exact hgood _ (Nat.le_refl _)

-- A concrete variable-height tier has an expanding sequence of good
-- tower windows: the band j is [tower(2j),tower(2j+2)).
-- This theorem uses only the local upper-bound condition on that band.
theorem tower_band_iteration (t : Nat→Nat) (a C j k : Nat)
    (hj:1≤j) (hc:1≤C)
    (ha:a+2≤tower (2*j)) (hv:3*C≤tower j)
    (hp:(tower j)^(3^(k+1))≤tower (j+1))
    (hband:∀ n,tower (2*j)≤n→n<tower (2*j+2)→t n≤G j n) :
    t (iter (H t a C) k (tower (2*j)))≤2^(tower (2*j)) := by
  let m:=tower (2*j)
  let y:=tower j
  have hy:0<y:=by unfold y tower;exact E_pos _ _ (by decide)
  have hwall:tower (2*j+1)<tower (2*j+2):=by
    rw [show 2*j+2=(2*j+1)+1 by omega]
    exact two_pow_gt (tower (2*j+1))
  have localPow (i : Nat) (hi:i≤k+1) : y^(3^i)≤tower (j+1):=by
    have h:=Nat.pow_le_pow_right (show 0<(3:Nat) by decide) hi
    exact Nat.le_trans (Nat.pow_le_pow_right hy h) hp
  have hiter:∀ i≤k, iter (H t a C) i m≤E j (y^(3^i)):=by
    intro i hi
    induction i with
    | zero=>simp [iter,y,m,tower_anchor]
    | succ i ih =>
      have hprev:=ih (by omega)
      have hstart:m≤iter (H t a C) i m:=iter_nondecreasing _ (fun x=>H_expansive t a C x hc) m 0 i (by omega)
      have hwbound:=tower_envelope_below_wall j _ (localPow i (by omega))
      have hbelow:iter (H t a C) i m<tower (2*j+2):=by omega
      have hvpow:y≤y^(3^i):=by
        have h:=Nat.pow_le_pow_right hy (show 1≤3^i by have :=Nat.pow_pos (show 0<(3:Nat) by decide) (n:=i);omega)
        simpa using h
      have h:=tier_stage_bound t a C j (iter (H t a C) i m) (y^(3^i)) hj hc
        (by omega) (by omega) hprev (hband _ hstart hbelow)
      rw [iter]
      rw [←Nat.pow_mul,←Nat.pow_succ] at h
      exact h
  have hk:=hiter k (Nat.le_refl _)
  have hstart:m≤iter (H t a C) k m:=iter_nondecreasing _ (fun x=>H_expansive t a C x hc) m 0 k (by omega)
  have hwbound:=tower_envelope_below_wall j _ (localPow k (by omega))
  have hbelow:iter (H t a C) k m<tower (2*j+2):=by omega
  have htime:=Nat.le_trans (hband _ hstart hbelow) (tier_coordinate j _ _ hk)
  have hpow: (y^(3^k))^2≤y^(3^(k+1)):=by
    rw [←Nat.pow_mul,Nat.pow_succ 3 k]
    apply Nat.pow_le_pow_right hy
    omega
  have hfinal:=Nat.le_trans htime (Nat.le_trans (E_mono j _ _ hpow)
    (tower_envelope_below_wall j _ (localPow (k+1) (Nat.le_refl _))))
  exact hfinal

#print axioms two_pow_gt
#print axioms tier_stage_bound
#print axioms H_expansive
#print axioms iter_nondecreasing
#print axioms exact_prefix_to_coarse
#print axioms tower_band_iteration
#print axioms clog_le_iff
#print axioms L_le_E
#print axioms E_strict
#print axioms L_E_inverse
#print axioms tier_coordinate
#print axioms tier_mono_in_height
#print axioms extra_tier_dominates
#print axioms tower_anchor_coordinate
#print axioms iter_add
#print axioms iter_mono
#print axioms iter_sq_lower
#print axioms H_mono
#print axioms H_sq
#print axioms addTwo_le_twoPow
#print axioms H_power_envelope
#print axioms orbit_envelope
#print axioms orbit_to_exponential
#print axioms growth_window_from_degree_window
#print axioms coarse_to_clock
#print axioms E_add
#print axioms E_mono
#print axioms tower_anchor
#print axioms tower_wall
#print axioms tower_envelope_below_wall
#print axioms E_mul_ge_pow
#print axioms tier_padding_absorb
#print axioms cubic_orbit
#print axioms tier_cubic_wall
end Growth1131
