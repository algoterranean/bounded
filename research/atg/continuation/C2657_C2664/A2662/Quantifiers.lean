import Std
namespace HardWindow2662

def InfiniteOn (S : Nat → Prop) : Prop := ∀ N, ∃ m, N < m ∧ S m

def DenseSuccess (PSet : (Nat → Prop)→Prop) (Success : Nat→Nat→Prop) : Prop :=
  ∀ S, PSet S → InfiniteOn S → ∃ j, InfiniteOn (fun m => S m ∧ Success j m)

/-- The obstruction is relative to one infinite feasible unary region.
Each producer may have its own finite failure threshold. -/
theorem eventual_fail_obstruct (PSet : (Nat → Prop)→Prop) (Success : Nat→Nat→Prop)
    (S : Nat→Prop) (hs : PSet S) (hi : InfiniteOn S)
    (hf : ∀ j, ∃ N, ∀ m, N < m → S m → ¬ Success j m) :
    ¬ DenseSuccess PSet Success := by
  intro hb
  obtain ⟨j,hj⟩ := hb S hs hi
  obtain ⟨N,hN⟩ := hf j
  obtain ⟨m,hm,hs',hgood⟩ := hj N
  exact hN m hm hs' hgood

/-- A successful fixed pack producer bounds actual projected certificates
for every row in the polynomial window, with a producer-dependent exponent. -/
theorem window_hard_obstruct (PSet : (Nat → Prop)→Prop) (Success : Nat→Nat→Prop)
    (S : Nat→Prop) (hs : PSet S) (hi : InfiniteOn S)
    (inWindow : Nat→Nat→Prop) (proofCost : Nat→Nat)
    (bound : ∀ j, ∃ e, ∀ m, Success j m → ∀ n, inWindow m n → proofCost n ≤ (m+2)^e)
    (hard : ∀ e, ∃ N, ∀ m, N < m → S m →
      ∃ n, inWindow m n ∧ (m+2)^e < proofCost n) : ¬ DenseSuccess PSet Success := by
  apply eventual_fail_obstruct PSet Success S hs hi
  intro j
  obtain ⟨e,he⟩ := bound j
  obtain ⟨N,hN⟩ := hard e
  refine ⟨N,fun m hm hs' hj=>?_⟩
  obtain ⟨n,hn,hbad⟩ := hN m hm hs'
  exact (Nat.not_le_of_gt hbad) (he m hj n hn)

/-- An eventual success bound cannot be inferred just from unbounded
hardness failure thresholds on unrelated seeds. -/
theorem parity_disagreement (N : Nat) :
    (∃ m>N, m%2=0) ∧ (∃ m>N,m%2=1) := by
  exact ⟨⟨2*(N+1),by omega,by omega⟩,⟨2*(N+1)+1,by omega,by omega⟩⟩

/-- Formal cost of an accepted pack's fixed query projection: concatenating
paid input, roster, receipt and unary seed needs only their total cap. -/
theorem combined_paid_bound (m a b c A B C e : Nat)
    (ha : a ≤ A*(m+2)^e) (hb : b ≤ B*(m+2)^e) (hc : c ≤ C*(m+2)^e)
    (he : 1≤e) : m+a+b+c ≤ (1+A+B+C)*(m+2)^e := by
  have hm : m ≤ (m+2)^e := by
    have hp : (m+2)^1 ≤ (m+2)^e := Nat.pow_le_pow_right (by omega) he
    simpa using Nat.le_trans (show m≤m+2 by omega) (by simpa using hp)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

/-- Every unbounded set partitioned by a Boolean verdict has an unbounded
side. This is the precise finite-side argument for the tally bi-immunity obstruction. -/
theorem infinite_verdict_side (S : Nat→Prop) (b : Nat→Bool) (h : InfiniteOn S) :
    InfiniteOn (fun m=>S m ∧ b m=true) ∨ InfiniteOn (fun m=>S m ∧ b m=false) := by
  classical
  by_cases hp : InfiniteOn (fun m=>S m ∧ b m=true)
  · exact Or.inl hp
  · right
    unfold InfiniteOn at hp
    have hex : ∃ N, ¬ ∃ m, N<m ∧ S m ∧ b m=true := by
      apply Classical.byContradiction
      intro hn
      apply hp
      intro N
      apply Classical.byContradiction
      intro hbad
      exact hn ⟨N,hbad⟩
    obtain ⟨N,hN⟩ := hex
    intro K
    obtain ⟨m,hm,hs⟩ := h (max K N)
    refine ⟨m,by omega,hs,?_⟩
    cases hb:b m
    · rfl
    · exfalso
      exact hN ⟨m,by omega,hs,hb⟩

/-- If the fixed actual classifier's successful seeds have both P-definable
correct verdict sides, no relative bi-immune target can have such successes. -/
theorem biimmune_obstruct (PSet : (Nat→Prop)→Prop) (target : Nat→Prop)
    (S : Nat→Prop) (b : Nat→Bool) (h : InfiniteOn S)
    (hyes : PSet (fun m=>S m ∧ b m=true)) (hno : PSet (fun m=>S m ∧ b m=false))
    (correct : ∀ m, S m → (b m=true ↔ target m))
    (immune : ∀ A, PSet A → (∀ m, A m → target m) → ¬ InfiniteOn A)
    (coimmune : ∀ A, PSet A → (∀ m, A m → ¬ target m) → ¬ InfiniteOn A) : False := by
  rcases infinite_verdict_side S b h with hy|hn
  · exact immune _ hyes (fun m hm=>(correct m hm.1).mp hm.2) hy
  · apply coimmune _ hno _ hn
    intro m hm ht
    have hh := (correct m hm.1).mpr ht
    rw [hm.2] at hh
    contradiction

#print axioms infinite_verdict_side
#print axioms biimmune_obstruct
#print axioms eventual_fail_obstruct
#print axioms window_hard_obstruct
#print axioms parity_disagreement
#print axioms combined_paid_bound
end HardWindow2662
