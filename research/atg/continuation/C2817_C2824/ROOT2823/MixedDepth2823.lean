import Std
namespace MixedDepth2823

def parity : List Bool → Bool
 | [] => false
 | b::bs => Bool.xor b (parity bs)

theorem parity_append (xs ys : List Bool) : parity (xs++ys) = Bool.xor (parity xs) (parity ys) := by
  induction xs with
  | nil => simp [parity]
  | cons a xs ih =>
    simp only [List.cons_append,parity,ih]
    cases a <;> cases parity xs <;> cases parity ys <;> rfl

/-- Any omitted selector bit can select either desired arithmetic place. -/
theorem free_selector (pre post : List Bool) (want : Bool) :
    ∃ b, parity (pre ++ (b::post))=want := by
  refine ⟨Bool.xor (Bool.xor (parity pre) (parity post)) want,?_⟩
  rw [parity_append]
  simp only [parity]
  cases parity pre <;> cases parity post <;> cases want <;> rfl

/-- Full and partial fibres in a bounded-degree clique blow-up. -/
theorem blowup_bound (s L f part B edge : Nat)
    (hs : s ≤ L*(f+part)) (hf : f ≤ B*edge) (hp : part ≤ edge) :
    s ≤ L*((B+1)*edge) := by
  have h : f+part ≤ (B+1)*edge := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.le_trans hs (Nat.mul_le_mul_left L h)

/-- Connectedness after K edge deletions plus original edge expansion
retains a uniform expansion constant. Counts are integers; B is inverse expansion. -/
theorem robust_boundary (s B before after K : Nat)
    (h : s ≤ B*before) (loss : before ≤ after+K) (conn : 1 ≤ after) :
    s ≤ (B*(K+1))*after := by
  have hk : K ≤ K*after := by simpa using Nat.mul_le_mul_left K conn
  have hnext : before ≤ (K+1)*after := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [Nat.mul_assoc]
  exact Nat.le_trans h (Nat.mul_le_mul_left B hnext)

/-- A proper nonempty cut in an L-clique has at least L−1 edges. -/
theorem clique_cut (L a : Nat) (ha : 0<a) (hl : a<L) : L-1 ≤ a*(L-a) := by
  have h1 : a=(a-1)+1 := by omega
  have h2 : L-a=(L-a-1)+1 := by omega
  have hm : a*(L-a) = ((a-1)+1)*((L-a-1)+1) := by congr 1 <;> omega
  rw [hm]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
  omega

/-- An explicit product-ring nonzero constant has a nonzero coordinate:
projection cannot evade a single-field lower bound. -/
theorem product_nonzero {I R : Type} [Zero R] (c : I → R) (h : c ≠ fun _ => 0) :
    ¬ ∀ i, c i = 0 := by
  intro h0
  apply h
  funext i
  exact h0 i

#print axioms parity_append
#print axioms free_selector
#print axioms blowup_bound
#print axioms robust_boundary
#print axioms clique_cut
#print axioms product_nonzero
end MixedDepth2823
