import Std
namespace Root3343

/-- The two packed tracks use high, low and head bits in six-cell columns. -/
def pos (column track offset : Nat) : Nat := 1 + 6*column + 3*track + offset

theorem address_unique {c c' t t' i i' : Nat}
    (ht:t<2) (ht':t'<2) (hi:i<3) (hi':i'<3)
    (h:pos c t i=pos c' t' i') : c=c' ∧ t=t' ∧ i=i' := by
  unfold pos at h
  omega

theorem marker_in_grid {c t : Nat} (ht:t<2) :
    1+6*c ≤ pos c t 2 ∧ pos c t 2 < 1+6*(c+1) := by
  unfold pos
  omega

theorem right_marker (c t : Nat) : pos (c+1) t 2 = pos c t 2 + 6 := by
  unfold pos
  omega

theorem left_marker (c t : Nat) (h:0<c) : pos (c-1) t 2 + 6=pos c t 2 := by
  unfold pos
  omega

theorem first_marker_after_clamp {t:Nat} (ht:t<2) :
    pos 0 t 2≤6 ∧ 0<pos 0 t 2 := by
  unfold pos
  omega

def geo (m : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => geo m h + m^h

theorem geo_le_power {m:Nat} (hm:2≤m) (h:Nat) : geo m h≤m^h := by
  induction h with
  | zero => simp [geo]
  | succ h ih =>
    rw [geo, Nat.pow_succ]
    have hh : 2*m^h≤m*m^h := Nat.mul_le_mul_right _ hm
    rw [Nat.mul_comm m] at hh
    omega

theorem exponent_le_power {m:Nat} (hm:2≤m) (h:Nat) : h+1≤m^h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.pow_succ]
    have hh : m^h*2≤m^h*m := Nat.mul_le_mul_left _ hm
    omega

/-- Exact elapsed of the imported cap prelude; both parity branches counted. -/
def setup (n h : Nat) : Nat :=
  let m:=n+2
  let B:=m^h
  2*n+m+9 + (3*m+4)*geo m h + 5*h
    + (if h%2=0 then 3*B+5 else 0) + 2*m+2

theorem setup_bound (n h:Nat) (hh:1≤h) : setup n h≤20*((n+2)^h+2)^2 := by
  let m:=n+2
  let B:=m^h
  have hm : 2≤m := by dsimp [m];omega
  have hB : m≤B := by
    dsimp [B]
    simpa using (Nat.pow_le_pow_right (by omega : 0<m) hh)
  have hn : n≤B := by dsimp [m] at hB;omega
  have hg : geo m h≤B := geo_le_power hm h
  have he : h≤B := by have := exponent_le_power hm h;omega
  have hp : (3*m+4)*geo m h≤ (3*B+4)*B :=
    Nat.mul_le_mul (by omega) hg
  have hp' : (3*B+4)*B ≤ 4*(B+2)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    have a : (3*B+4)*B≤(4*(B+2))*B := Nat.mul_le_mul_right _ (by omega)
    have b : (4*(B+2))*B≤(4*(B+2))*(B+2) := Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_trans a (by simpa only [Nat.mul_assoc] using b)
  have hsq : B+2≤(B+2)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    simpa using (Nat.mul_le_mul_left (B+2) (by omega : 1≤B+2))
  change 2*n+m+9+(3*m+4)*geo m h+5*h+(if h%2=0 then 3*B+5 else 0)+2*m+2 ≤20*(B+2)^2
  split <;> omega

/-- Uniform per-source-step physical cap with conservative linear scan cost. -/
def elapsed (cost : Nat→Nat) : Nat→Nat
  | 0 => 0
  | s+1 => elapsed cost s + cost s

theorem macro_bound (cost:Nat→Nat) (bound:∀ i, cost i≤300*(i+2))
    (T:Nat) : elapsed cost T≤300*(T+2)^2 := by
  induction T with
  | zero => simp [elapsed]
  | succ T ih =>
    rw [elapsed]
    have hi:=bound T
    have hs : (T+2)^2+(T+2)≤(T+1+2)^2 := by
      rw [Nat.pow_succ,Nat.pow_one,Nat.pow_succ,Nat.pow_one]
      have he : T+1+2=T+2+1 := by omega
      rw [he,Nat.mul_add (T+2+1),Nat.mul_one]
      have hmul : (T+2)*(T+2)≤(T+2+1)*(T+2) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.add_le_add hmul (by omega)
    omega

theorem scaled_cap (n h:Nat) (hh:1≤h) (cost:Nat→Nat)
    (bound:∀ i,cost i≤300*(i+2)) :
    setup n h + 20 + elapsed cost ((n+2)^h) + 1 ≤ 400*((n+2)^h+2)^2 := by
  have a:=setup_bound n h hh
  have b:=macro_bound cost bound ((n+2)^h)
  have c: 2≤((n+2)^h+2)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    have := Nat.mul_le_mul (by omega : 1≤(n+2)^h+2) (by omega : 2≤(n+2)^h+2)
    simpa using this
  omega

/-- A degree determined internally by h absorbs fixed prelude/interpreter
overhead; no external constant bound on h is assumed. -/
theorem cap_exponent (n h : Nat) (hh:1≤h) :
    400*((n+2)^h+2)^2 ≤ (n+2)^(2*h+11) := by
  let m:=n+2
  let B:=m^h
  have hm:2≤m := by dsimp [m];omega
  have hB:m≤B := by
    dsimp [B]
    simpa using (Nat.pow_le_pow_right (by omega : 0<m) hh)
  have hb:B+2≤2*B := by omega
  have hsq:(B+2)^2≤(2*B)^2 := Nat.pow_le_pow_left hb 2
  have h1:400*(B+2)^2≤400*(2*B)^2 := Nat.mul_le_mul_left _ hsq
  have h2:(2*B)^2=4*B^2 := by rw [Nat.mul_pow]
  have h3:1600≤m^11 := by
    have := Nat.pow_le_pow_left hm 11
    exact Nat.le_trans (by decide : 1600≤2^11) this
  have h4 : 1600*B^2≤m^11*B^2 := Nat.mul_le_mul_right _ h3
  have he : B^2=m^(2*h) := by dsimp [B];rw [Nat.mul_comm 2 h, Nat.pow_mul]
  change 400*(B+2)^2 ≤ m^(2*h+11)
  rw [h2, ←Nat.mul_assoc] at h1
  have he' : m^11*B^2=m^(2*h+11) := by rw [he,←Nat.pow_add,Nat.add_comm 11]
  exact Nat.le_trans h1 (he' ▸ h4)
#print axioms cap_exponent
#print axioms address_unique
#print axioms marker_in_grid
#print axioms right_marker
#print axioms left_marker
#print axioms first_marker_after_clamp
#print axioms geo_le_power
#print axioms exponent_le_power
#print axioms setup_bound
#print axioms macro_bound
#print axioms scaled_cap
end Root3343
