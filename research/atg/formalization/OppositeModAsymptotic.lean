import OppositeModNetwork
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-! Exact eventual choice of ordinary integer approximation parameters.
Only the standard growth of an exponential over a fixed polynomial is
used; all comparisons in the resulting circuit theorem are natural. -/
namespace ATG.OppositeModNetwork
open ATG.BooleanFieldApprox ATG.PolynomialApproxComposition
open ATG.BooleanTensorLower ATG.ResidueCharacterApprox
noncomputable section

theorem eventually_coeff_pow (C D : Nat) :
    ∃ K : Nat, ∀ k≥K,C*k^D<2^k := by
  let H := 2^(D+1)*(D+1).factorial
  refine ⟨max (2*D) (H*C+1),fun k hk=>?_⟩
  have hkD : 2*D≤k := (le_max_left _ _).trans hk
  have hkC : H*C<k := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hk)
  have hkpos : 0<k := by omega
  have hchoose : k.choose (D+1)≤2^k := by
    rw [←Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hdesc := Nat.pow_sub_le_descFactorial k (D+1)
  have hhalf : k≤2*(k+1-(D+1)) := by omega
  have hlarge : H*(C*k^D)<H*2^k := by
    calc
      _ = (H*C)*k^D := by ac_rfl
      _ < k*k^D := Nat.mul_lt_mul_of_pos_right hkC (Nat.pow_pos hkpos)
      _ = k^(D+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ (2*(k+1-(D+1)))^(D+1) := Nat.pow_le_pow_left hhalf _
      _ = 2^(D+1)*(k+1-(D+1))^(D+1) := mul_pow _ _ _
      _ ≤ 2^(D+1)*k.descFactorial (D+1) := Nat.mul_le_mul_left _ hdesc
      _ = H*k.choose (D+1) := by rw [Nat.descFactorial_eq_factorial_mul_choose]; dsimp [H]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hchoose
  exact Nat.lt_of_mul_lt_mul_left hlarge

theorem eventual_parameters (p q C B D : Nat) (hp : 2≤p) :
    ∃ N₀, ∀ n≥N₀, ∃ r d s : Nat,
      0<r ∧ (r*(p-1))^D≤d ∧ d+s+s<n ∧
        16*(n-2*s-1)^2≤n/2+1 ∧
        8*q*(C*(n+1)^B)<3*p^r := by
  let c := 8*q*C+1
  let A := (2*B+c)*(p-1)
  let L := A^D+2
  obtain ⟨K,hK⟩ := eventually_coeff_pow (32*L^2) (2*D)
  let k₀ := max K 1
  refine ⟨2^k₀,fun n hn=>?_⟩
  let k := Nat.log 2 n
  have hnpos : 0<n := (by positivity : 0<2^k₀).trans_le hn
  have hk : k₀≤k := (Nat.le_log_iff_pow_le (by decide : 1<2) hnpos.ne').mpr hn
  have hk1 : 1≤k := (le_max_right K 1).trans hk
  have hkK : K≤k := (le_max_left K 1).trans hk
  have hpow : 2^k≤n := Nat.pow_le_of_le_log hnpos.ne' le_rfl
  have hn1 : n+1≤2^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  let r := (k+1)*B+c
  let d := (r*(p-1))^D
  let s := (n-d-1)/2
  have hrlin : r*(p-1)≤A*k := by
    have hr : r≤(2*B+c)*k := by
      dsimp [r]
      nlinarith
    dsimp [A]
    calc
      _≤((2*B+c)*k)*(p-1) := Nat.mul_le_mul_right _ hr
      _ = _ := by ac_rfl
  have hdlin : d≤A^D*k^D := by
    dsimp [d]
    rw [←mul_pow]
    exact Nat.pow_le_pow_left hrlin _
  have hkD : 1≤k^D := Nat.pow_pos (by omega)
  have hds : d+2≤L*k^D := by dsimp [L]; nlinarith
  have hds2 : 32*(d+2)^2≤32*L^2*k^(2*D) := by
    calc
      _ ≤ 32*(L*k^D)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hds 2)
      _ = _ := by rw [mul_pow,←pow_mul]; ring_nf
  have hbound : 32*(d+2)^2<n := (hds2.trans_lt (hK k hkK)).trans_le hpow
  have hdlt : d<n := by nlinarith
  have hss : 2*s≤n-d-1 ∧ n-d-1<2*s+2 := by
    dsimp [s]
    omega
  have hgap : d+s+s<n := by omega
  have hw : n-2*s-1≤d+1 := by omega
  have hwidth : 16*(n-2*s-1)^2≤n/2+1 := by
    have hh : 16*(n-2*s-1)^2≤16*(d+2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hrpos : 0<r := by dsimp [r,c]; omega
  have hc : 8*q*C<2^c := by
    dsimp [c]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1<2))
  have hbig : 8*q*(C*(n+1)^B)<p^r := by
    calc
      _ = (8*q*C)*(n+1)^B := by ac_rfl
      _ ≤ (8*q*C)*(2^(k+1))^B := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 _)
      _ < 2^c*(2^(k+1))^B := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = 2^r := by dsimp [r]; rw [←pow_mul,←pow_add]; congr 1; omega
      _ ≤ p^r := Nat.pow_le_pow_left hp _
  have h3 : p^r≤3*p^r := by omega
  exact ⟨r,d,s,hrpos,le_rfl,hgap,hwidth,hbig.trans_le h3⟩

#print axioms eventually_coeff_pow
#print axioms eventual_parameters
end
end ATG.OppositeModNetwork
