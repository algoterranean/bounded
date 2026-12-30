import Mathlib.Data.Nat.Size
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Z2739

def dlog (n : ℕ) : ℕ := n.size.size

theorem dlog_mono {x y : ℕ} (h : x ≤ y) : dlog x ≤ dlog y :=
  Nat.size_le_size (Nat.size_le_size h)

/-- The exact ordinary double-length marker, at every positive length. -/
theorem marker_exact (n : ℕ) (hn : 0 < n) :
    dlog (2^(2^(n-1)-1)) = n := by
  unfold dlog
  rw [Nat.size_pow]
  have hp : 0 < (2:ℕ)^(n-1) := by positivity
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hp)), Nat.size_pow]
  omega

theorem marker_surjective (n : ℕ) : ∃ x : ℕ, dlog x = n := by
  by_cases hn : n = 0
  · subst n
    exact ⟨0, by simp [dlog]⟩
  · exact ⟨_, marker_exact n (Nat.pos_of_ne_zero hn)⟩

theorem double_length_poly {x y d : ℕ} (h : y.size ≤ (x.size+2)^d) :
    dlog y ≤ d*(dlog x+1)+1 := by
  have hx : x.size < 2^(dlog x) := Nat.size_le.mp (le_rfl)
  have hp : 0 < (2:ℕ)^(dlog x) := by positivity
  have hs : x.size+2 ≤ 2^(dlog x+1) := by
    rw [pow_succ]
    omega
  have hpow : y.size ≤ 2^((dlog x+1)*d) := by
    rw [pow_mul]
    exact h.trans (Nat.pow_le_pow_left hs d)
  unfold dlog
  rw [Nat.mul_comm d]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have hpos : 0 < (2:ℕ)^((x.size.size+1)*d) := by positivity
  unfold dlog at hpow
  omega

def Down (J : ℕ → Prop) : Prop :=
  ∀ {a b}, a ≤ b → J b → J a

def Add (J : ℕ → Prop) : Prop :=
  ∀ {a b}, J a → J b → J (a+b)

def NumCut (J : ℕ → Prop) (x : ℕ) : Prop := J (dlog x)

theorem cut_down {J : ℕ → Prop} (hJ : Down J)
    {x y : ℕ} (hxy : x ≤ y) (hy : NumCut J y) : NumCut J x :=
  hJ (dlog_mono hxy) hy

theorem add_multiples {J : ℕ → Prop} (hadd : Add J)
    (hz : J 0) {a : ℕ} (ha : J a) (k : ℕ) : J (k*a) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Nat.succ_mul]; exact hadd ih ha

theorem cut_poly_closed {J : ℕ → Prop} (hJ : Down J) (hadd : Add J)
    (hz : J 0) (ho : J 1) {x y d : ℕ} (hx : NumCut J x)
    (hpoly : y.size ≤ (x.size+2)^d) : NumCut J y := by
  exact hJ (double_length_poly hpoly) (hadd (add_multiples hadd hz (hadd hx ho) d) ho)

theorem exact_loglog (J : ℕ → Prop) (n : ℕ) :
    (∃ x : ℕ, NumCut J x ∧ dlog x = n) ↔ J n := by
  constructor
  · rintro ⟨x,hx,he⟩
    unfold NumCut at hx
    rwa [he] at hx
  · intro hn
    obtain ⟨x,hx⟩ := marker_surjective n
    exact ⟨x, by unfold NumCut; rwa [hx], hx⟩

theorem next_power_unpaid {a C k : ℕ} (ha : 0 < a) (hc : C < a) :
    C*a^k < a^(k+1) := by
  rw [pow_succ]
  calc
    C*a^k < a*a^k := Nat.mul_lt_mul_of_pos_right hc (by positivity)
    _ = a^k*a := Nat.mul_comm ..

theorem finite_payment {a j k : ℕ} (hjk : j ≤ k) :
    (a+2)^j ≤ (a+2)^k :=
  Nat.pow_le_pow_right (by omega) hjk

def GoodOn (Good : ℕ → Prop) (a b : ℕ) :=
  ∀ n, a ≤ n → n ≤ b → Good n

theorem good_shrink {Good : ℕ → Prop} {a b c : ℕ}
    (h : b ≤ c) (hg : GoodOn Good a c) : GoodOn Good a b :=
  fun n hn hnb => hg n hn (hnb.trans h)

theorem union_good {Good J : ℕ → Prop} {a : ℕ}
    {bounds : ℕ → ℕ}
    (cover : ∀ n, J n → ∃ k, n ≤ bounds k)
    (good : ∀ k, GoodOn Good a (bounds k)) :
    ∀ n, J n → a ≤ n → Good n := by
  intro n hn ha
  obtain ⟨k,hk⟩ := cover n hn
  exact good k n ha hk

/-- Every exponential-size paid computation at a LogLog length
    is in the numerical cut; this pays literal trace strings. -/
theorem exponential_receipt {J : ℕ → Prop} (hJ : Down J) (hadd : Add J)
    (hz : J 0) (ho : J 1) {n y d c : ℕ} (hn : J n) (hc : J c)
    (h : y.size ≤ 2^(d*n+c)) : NumCut J y := by
  have hlen : dlog y ≤ d*n+c+1 := by
    unfold dlog
    apply Nat.size_le.mpr
    rw [pow_succ]
    have hpos : 0 < (2:ℕ)^(d*n+c) := by positivity
    omega
  exact hJ hlen (hadd (hadd (add_multiples hadd hz hn d) hc) ho)

/-- Linear windows nest in the square good interval, while
    the explicitly adjacent bad point is reached by the cube. -/
theorem linear_within_square {a C : ℕ} (h : C ≤ a) :
    C*a ≤ a^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right a h

theorem cube_reaches_bad {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b)
    (hb' : b ≤ a^2) :
    b ≤ a^2+1 ∧ a^2+1 ≤ (b+2)^3 := by
  constructor
  · omega
  · have hmul : (a+2)^3 ≤ (b+2)^3 := Nat.pow_le_pow_left (by omega) 3
    have hh : a^2+1 ≤ (a+2)^3 := by
      have h3 : (a+2)^2 ≤ (a+2)^3 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    exact hh.trans hmul

#print axioms dlog_mono
#print axioms marker_exact
#print axioms marker_surjective
#print axioms double_length_poly
#print axioms cut_down
#print axioms add_multiples
#print axioms cut_poly_closed
#print axioms exact_loglog
#print axioms next_power_unpaid
#print axioms finite_payment
#print axioms good_shrink
#print axioms union_good
#print axioms exponential_receipt
#print axioms linear_within_square
#print axioms cube_reaches_bad
end Z2739
