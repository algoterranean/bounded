import Std
namespace ATG.Seed2900
-- A physical width L with p≤N=2^L<2p supplies at most 2
-- raw preimages per residue. Explicit injection into residue plus quotient.
theorem residue_class (p N x : Nat) (hp : 0<p) (hN : N<2*p) (hx : x<N) :
    x/p≤1 := by
  have hm := Nat.mod_add_div x p
  by_cases h : x/p≤1
  · exact h
  · have hh : 2≤x/p := by omega
    have hm2 := Nat.mul_le_mul_left p hh
    omega

theorem preimages (p N x y : Nat) (hp :0<p) (hN : N<2*p)
    (hx : x<N) (hy : y<N) (heq : x%p=y%p) (hq : x/p=y/p) :
    x=y := by
  have h₁ := Nat.mod_add_div x p
  have h₂ := Nat.mod_add_div y p
  rw [heq,hq] at h₁
  omega

-- False-claim decision tree: per-prefix at most B physical challenges
-- merge claims, then accept any completion; every other child residual false.
theorem bad_children (N B roots T A : Nat) (h : roots≤B) :
    roots*T+(N-roots)*A ≤ B*T+N*A := by
  have h₁ := Nat.mul_le_mul_right T h
  have h₂ := Nat.mul_le_mul_right A (Nat.sub_le N roots)
  omega

theorem step_bound (N B k A : Nat) (h : A≤k*B*N^(k-1)) (hk : k≠0) :
    B*N^k+N*A ≤ (k+1)*B*N^k := by
  have h₁ := Nat.mul_le_mul_left N h
  have hpow : N*N^(k-1)=N^k := by
    have h : k-1+1=k := by omega
    calc
      N*N^(k-1) = N^(k-1+1) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      _ = N^k := by rw [h]
  have he : N*(k*B*N^(k-1)) = k*B*N^k := by
    calc
      _ = k*B*(N*N^(k-1)) := by
        simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ = _ := by rw [hpow]
  rw [he] at h₁
  calc
    _ ≤ B*N^k+k*B*N^k := Nat.add_le_add_left h₁ _
    _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_comm]

-- Threshold ≥2/3 in a ±1/12 oracle implies true acceptance≥7/12.
-- Multiplying probabilities by shared denominator 12.
theorem margin (actual observed : Int) (h : observed≥8) (herr : observed-actual≤1) :
    actual≥7 := by omega

#print axioms residue_class
#print axioms preimages
#print axioms bad_children
#print axioms step_bound
#print axioms margin
end ATG.Seed2900
