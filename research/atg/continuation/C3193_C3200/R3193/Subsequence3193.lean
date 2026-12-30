import Std
namespace Subsequence3193
/-- Exact numerator calculation. Each fixed attack is sampled with
weight 1/K after padding to a common finite coin sample. A mixture
success <= n^{-(k+1)}, K<=n, forces each success <= n^-k. -/
theorem mixture_bound (a s D K n k : Nat)
    (ha:a≤s) (hK:K≤n) (hn:0<n)
    (hm:s*n^(k+1)≤K*D) : a*n^k≤D := by
  apply Nat.le_of_mul_le_mul_right (c:=n) _ hn
  calc
    (a*n^k)*n = a*n^(k+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
    _ ≤ s*n^(k+1) := Nat.mul_le_mul_right _ ha
    _ ≤ K*D := hm
    _ ≤ n*D := Nat.mul_le_mul_right _ hK
    _ = D*n := Nat.mul_comm _ _

/-- Simultaneous arbitrarily late finite security guarantees. Existence
is classical; no computable selector for security lengths is claimed. -/
noncomputable def subseq (G : Nat→Nat→Prop)
    (h : ∀ k N,∃n≥N,G k n) : Nat→Nat
  | 0 => Classical.choose (h 0 1)
  | k+1 => Classical.choose (h (k+1) (subseq G h k + 1))

theorem subseq_good (G : Nat→Nat→Prop) (h : ∀ k N,∃n≥N,G k n) :
    ∀ k, G k (subseq G h k) := by
  intro k
  cases k with
  | zero => exact (Classical.choose_spec (h 0 1)).2
  | succ k => exact (Classical.choose_spec (h (k+1) (subseq G h k+1))).2

theorem subseq_step (G:Nat→Nat→Prop) (h:∀k N,∃n≥N,G k n) :
    ∀k,subseq G h k<subseq G h (k+1) := by
  intro k
  have ht := (Classical.choose_spec (h (k+1) (subseq G h k + 1))).1
  exact ht

theorem eventual_on_subseq (G : Nat→Nat→Prop)
    (h : ∀ k N,∃n≥N,G k n)
    (mono : ∀ i j n,i≤j→G j n→G i n) :
    ∀ i, ∀ j≥i, G i (subseq G h j) := by
  intro i j hij
  exact mono i j _ hij (subseq_good G h j)

/-- Every eventual property on all lengths holds eventually along the
same selected increasing sequence. -/
theorem subseq_lower (G:Nat→Nat→Prop) (h:∀k N,∃n≥N,G k n) :
    ∀ k,k≤subseq G h k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have hlt:=subseq_step G h k
    omega

theorem restrict_eventual (G:Nat→Nat→Prop) (h:∀k N,∃n≥N,G k n)
    (P:Nat→Prop) (hp:∃N,∀n≥N,P n) :
    ∃K,∀j≥K,P (subseq G h j) := by
  obtain ⟨N,hN⟩:=hp
  exact ⟨N,fun j hj=>hN _ (Nat.le_trans hj (subseq_lower G h j))⟩

#print axioms mixture_bound
#print axioms subseq_good
#print axioms subseq_step
#print axioms eventual_on_subseq
#print axioms subseq_lower
#print axioms restrict_eventual
end Subsequence3193
