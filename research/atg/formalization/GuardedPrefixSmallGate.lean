import GuardedPrefixTruthTable

/-! Exact arbitrary Boolean gate of small finite fan-in inserted into
the actual shared-seed polynomial approximation tree. Correctness
needs only actual true Boolean child values; no assumption about
approximate child values or probabilistic independence is used. -/
namespace ATG.GuardedPrefixTruthTable
open BigOperators MvPolynomial ATG.BooleanTensorLower ATG.GuardedPrefixTruthTable
open ATG.PolynomialApproxComposition
noncomputable section

variable {p : Nat} [Fact p.Prime]
variable {k : Nat} {S α : Type*}

def decodeBool (x : Fin k→ZMod p) : Fin k→Bool := fun i=>decide (x i=1)

def tableTruth (f : (Fin k→Bool)→Bool) (x : Fin k→ZMod p) : ZMod p :=
  if f (decodeBool x) then 1 else 0

theorem binary_decode (x : Fin k→ZMod p) (h : ∀ i,x i=0 ∨ x i=1) :
    bitVec (decodeBool x)=x := by
  funext i
  rcases h i with h0|h1
  · simp [decodeBool,bitVec,h0]
  · simp [decodeBool,bitVec,h1]

theorem table_exact_on_true (f : (Fin k→Bool)→Bool) (x : Fin k→ZMod p)
    (h : ∀ i,x i=0 ∨ x i=1) :
    eval x (truthPolynomial (p:=p) f)=tableTruth f x := by
  have he := binary_decode x h
  unfold tableTruth
  change eval x (truthPolynomial f)=if f (decodeBool x) then 1 else 0
  conv_lhs => rw [←he]
  exact truthPolynomial_eval f (decodeBool x)

/-- The gate uses a seed-independent interpolation polynomial: its local
    error is zero whenever its actual Boolean children are supplied. -/
def smallGate (f : (Fin k→Bool)→Bool) (c : Fin k→Tree (ZMod p) S α) :
    Tree (ZMod p) S α :=
  .gate k (tableTruth f) (fun _=>truthPolynomial f) c

theorem smallGate_true_binary (f : (Fin k→Bool)→Bool)
    (c : Fin k→Tree (ZMod p) S α) (x : α→ZMod p) :
    trueValue x (smallGate f c)=0 ∨ trueValue x (smallGate f c)=1 := by
  change tableTruth f _=0 ∨ tableTruth f _=1
  unfold tableTruth
  split <;> simp

theorem smallGate_degreeBound (s : S) (L d : Nat)
    (f : (Fin k→Bool)→Bool) (c : Fin k→Tree (ZMod p) S α) (hk : k≤L)
    (hc : ∀ i,degreeBound s L d (c i)) :
    degreeBound s L (d+1) (smallGate f c) := by
  refine ⟨?_,hc⟩
  exact (truthPolynomial_degree (p:=p) f).trans (by simpa using hk)

/-- Exact zero local error at the true predecessor tuple; the subtree's
    already-proved pointwise upper bounds are unchanged. -/
theorem smallGate_localErrorBound [Fintype S] (x : α→ZMod p) (E : Nat)
    (f : (Fin k→Bool)→Bool) (c : Fin k→Tree (ZMod p) S α)
    (hb : ∀ i,trueValue x (c i)=0 ∨ trueValue x (c i)=1)
    (hc : ∀ i,localErrorBound x E (c i)) :
    localErrorBound x E (smallGate f c) := by
  classical
  refine ⟨?_,hc⟩
  have he := table_exact_on_true f (fun i=>trueValue x (c i)) hb
  simp [smallGate,he]

theorem smallGate_good (x : α→ZMod p) (s : S)
    (f : (Fin k→Bool)→Bool) (c : Fin k→Tree (ZMod p) S α)
    (hb : ∀ i,trueValue x (c i)=0 ∨ trueValue x (c i)=1)
    (hc : ∀ i,goodAtTrue x s (c i)) :
    goodAtTrue x s (smallGate f c) :=
  ⟨table_exact_on_true f _ hb,hc⟩

/-- Resulting composite degree bound, using the same prior substitution
theorem, not multiplying seed spaces or assuming independent errors. -/
theorem smallGate_composite_degree (s : S) (L d : Nat)
    (f : (Fin k→Bool)→Bool) (c : Fin k→Tree (ZMod p) S α)
    (hk : k≤L) (hL : 1≤L) (hc : ∀ i,degreeBound s L d (c i)) :
    (approximation s (smallGate f c)).totalDegree≤L^(d+1) :=
  approximation_degree _ _ _ _ (smallGate_degreeBound s L d f c hk hc) hL

#print axioms binary_decode
#print axioms table_exact_on_true
#print axioms smallGate_true_binary
#print axioms smallGate_degreeBound
#print axioms smallGate_localErrorBound
#print axioms smallGate_good
#print axioms smallGate_composite_degree
end
end ATG.GuardedPrefixTruthTable
