import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Finset.Nat

/-! Exact central-binomial estimates used in the MOD-character lower
bound. All estimates are integer inequalities; no asymptotics or
unverified Stirling estimate is assumed. -/
namespace ATG.CentralBinomialBounds
open Finset BigOperators

theorem central_square_bound (m : Nat) :
    (m+1)*(Nat.centralBinom m)^2≤(4^m)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hr := Nat.succ_mul_centralBinom_succ m
    have hsmall : (m+2)*4*(2*m+1)^2 ≤ 16*(m+1)^3 := by nlinarith
    have hpos : 0<(m+1)^2 := by positivity
    apply Nat.le_of_mul_le_mul_left ?_ hpos
    calc
      (m+1)^2*((m+1+1)*(Nat.centralBinom (m+1))^2) =
          (m+2)*((m+1)*Nat.centralBinom (m+1))^2 := by ring
      _ = ((m+2)*4*(2*m+1)^2)*(Nat.centralBinom m)^2 := by rw [hr]; ring
      _ ≤ (16*(m+1)^3)*(Nat.centralBinom m)^2 := Nat.mul_le_mul_right _ hsmall
      _ = (16*(m+1)^2)*((m+1)*(Nat.centralBinom m)^2) := by ring
      _ ≤ (16*(m+1)^2)*(4^m)^2 := Nat.mul_le_mul_left _ ih
      _ = (m+1)^2*(4^(m+1))^2 := by rw [pow_succ]; ring

theorem even_choose_square (m k : Nat) :
    (m+1)*((2*m).choose k)^2≤(2^(2*m))^2 := by
  have h := Nat.choose_le_centralBinom k m
  calc
    _ ≤ (m+1)*(Nat.centralBinom m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ ≤ (4^m)^2 := central_square_bound m
    _ = _ := by rw [pow_mul]; norm_num

theorem odd_choose_bound (m k : Nat) :
    (2*m+1).choose k≤2*Nat.centralBinom m := by
  cases k with
  | zero =>
    simp
    have h := Nat.centralBinom_pos m
    omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    have h1 := Nat.choose_le_centralBinom k m
    have h2 := Nat.choose_le_centralBinom k.succ m
    omega

theorem odd_choose_square (m k : Nat) :
    (m+1)*((2*m+1).choose k)^2≤(2^(2*m+1))^2 := by
  calc
    _ ≤ (m+1)*(2*Nat.centralBinom m)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (odd_choose_bound m k) _)
    _ = 4*((m+1)*(Nat.centralBinom m)^2) := by ring
    _ ≤ 4*(4^m)^2 := Nat.mul_le_mul_left _ (central_square_bound m)
    _ = _ := by
      have he : (2:Nat)^(2*m+1)=2*4^m := by rw [pow_succ,pow_mul]; norm_num [Nat.mul_comm]
      rw [he]
      ring

/-- Uniform integer square bound, includes odd and even N and every
coefficient, including k outside the range (where it is zero). -/
theorem choose_square_bound (N k : Nat) :
    (N/2+1)*(N.choose k)^2≤(2^N)^2 := by
  have he := Nat.div_add_mod N 2
  have hr : N%2<2 := Nat.mod_lt _ (by decide)
  rcases (show N%2=0 ∨ N%2=1 by omega) with h|h
  · have hN : N=2*(N/2) := by omega
    simpa only [←hN] using even_choose_square (N/2) k
  · have hN : N=2*(N/2)+1 := by omega
    simpa only [←hN] using odd_choose_square (N/2) k

def tailDim (N s : Nat) : Nat := ∑ k ∈ range (s+1), N.choose k

/-- Exact symmetric lower-tail deficit, charged by the number of omitted
central coefficients. Hypothesis 2s+1≤N ensures disjoint tails. -/
theorem tail_deficit (N s : Nat) (hs : 2*s+1≤N) :
    2^N ≤ 2*tailDim N s + (N-2*s-1)*(N.choose (N/2)) := by
  have hhi : (∑ k ∈ Ico (N-s) (N+1), N.choose k)=tailDim N s := by
    have h := sum_Ico_reflect (fun k=>N.choose k) 0 (m:=s+1) (n:=N) (by omega)
    have he : N+1-(s+1)=N-s := by omega
    rw [he,Nat.sub_zero] at h
    rw [←h,←range_eq_Ico]
    unfold tailDim
    apply sum_congr rfl
    intro k hk
    exact Nat.choose_symm (by have hh:=mem_range.mp hk; omega)
  have hmid : (∑ k ∈ Ico (s+1) (N-s),N.choose k)≤
      (N-2*s-1)*(N.choose (N/2)) := by
    calc
      _ ≤ ∑ _k ∈ Ico (s+1) (N-s),N.choose (N/2) :=
        sum_le_sum (fun k _=>Nat.choose_le_middle k N)
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Ico]
        have he : N-s-(s+1)=N-2*s-1 := by omega
        rw [he]
        simp
  have h1 := sum_range_add_sum_Ico (fun k=>N.choose k) (m:=s+1) (n:=N-s) (by omega)
  have h2 := sum_range_add_sum_Ico (fun k=>N.choose k) (m:=N-s) (n:=N+1) (by omega)
  rw [←h1,hhi,Nat.sum_range_choose] at h2
  unfold tailDim at h2 ⊢
  change ((∑ k ∈ range (s+1),N.choose k) + (∑ k ∈ Ico (s+1) (N-s),N.choose k))+
    (∑ k ∈ range (s+1),N.choose k) = 2^N at h2
  omega

/-- A convenient exact constant-fraction consequence, no square roots:
if 16·central-width²≤floor(N/2)+1, the width times a maximum coefficient
is at most one quarter of all Boolean inputs, hence tailDim≥3/8·2^N.
The stronger square inequality is kept separately for other constants. -/
theorem tail_three_eighths (N s : Nat) (hs : 2*s+1≤N)
    (hsmall : 16*(N-2*s-1)^2≤N/2+1) :
    3*2^N ≤ 8*tailDim N s := by
  let w := N-2*s-1
  let c := N.choose (N/2)
  have hb := choose_square_bound N (N/2)
  have hmul := Nat.mul_le_mul_right (c^2) hsmall
  have hh : (4*w*c)^2≤(2^N)^2 := by
    calc
      _ = (16*w^2)*(c^2) := by ring
      _ ≤ (N/2+1)*c^2 := hmul
      _ ≤ _ := hb
  have hc : 4*w*c≤2^N := by
    by_contra! h
    have hlt := Nat.pow_lt_pow_left h (by decide : (2:Nat)≠0)
    exact (not_lt_of_ge hh) hlt
  have he := tail_deficit N s hs
  change 2^N≤2*tailDim N s+w*c at he
  have hcc : 4*(w*c)≤2^N := by simpa [Nat.mul_assoc] using hc
  omega

#print axioms central_square_bound
#print axioms even_choose_square
#print axioms odd_choose_bound
#print axioms odd_choose_square
#print axioms choose_square_bound
#print axioms tail_deficit
#print axioms tail_three_eighths
end ATG.CentralBinomialBounds
