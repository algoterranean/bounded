import PaperIVCNFCount1078
namespace ATG.PaperIVCoordinate1077
open scoped BigOperators
open Polynomial
/-! The actual list of indexed decimal item weights fits below an explicit
extension degree with only linear many bits in its description. Therefore
the genuine monic polynomial remainder has no wrap, and the queried
coefficient recovers the satisfying assignment count in the base ring. -/

theorem all_items_bounded {n m : ℕ} (F : CNF3 n m)
    (j : Fin (n+m)) :
    totalColumns (rows F) (fun _ => true) j < 10 := by
  rw [← pack_unpack (n := n) (m := m) (fun _ => true)]
  exact allColumns_bounded F _ _ j

theorem literalWeights_sum_lt {n m : ℕ} (F : CNF3 n m) :
    (literalWeights F).sum < 10^(n+m) := by
  have hs : (literalWeights F).sum = selectedWeight (rows F) (fun _ => true) := by
    simp [literalWeights,selectedWeight,List.sum_ofFn]
  rw [hs,selection_code_eq]
  apply digitCode_lt
  exact all_items_bounded F

theorem target_lt {n m : ℕ} :
    digitCode (targetDigits n m) < 10^(n+m) := by
  apply digitCode_lt
  intro j
  exact Fin.addCases (motive := fun j => targetDigits n m j < 10)
    (fun i => by simp [targetDigits]) (fun i => by simp [targetDigits,Fin.addCases_right]) j

theorem decimal_bound_binary (k : ℕ) : 10^k ≤ 2^(4*k) := by
  calc
    10^k ≤ 16^k := Nat.pow_le_pow_left (by decide) k
    _ = 2^(4*k) := by rw [pow_mul]; rfl

def extensionDegree (n m : ℕ) := 2^(4*(n+m)+1)

theorem no_wrap_degree {n m : ℕ} (F : CNF3 n m) :
    (literalWeights F).sum < extensionDegree n m ∧
      digitCode (targetDigits n m) < extensionDegree n m := by
  have h := decimal_bound_binary (n+m)
  have hM : 10^(n+m) ≤ extensionDegree n m := h.trans (by
    unfold extensionDegree
    rw [pow_succ]
    omega)
  exact ⟨(literalWeights_sum_lt F).trans_le hM,target_lt.trans_le hM⟩

/-- Exact coefficient equality in the actual no-wrap monic quotient,
for every independently supplied field/ring coefficient a. If the
modulus is irreducible the same remainder is its unique power-basis
coordinate. No hardness metatheorem or irreducibility premise is hidden. -/
theorem cnf_quotient_coefficient {R : Type*} [CommRing R] [Nontrivial R] {n m : ℕ}
    (F : CNF3 n m) (a : R)
    [Fintype (SatAssignments (clauseTally F))] [Fintype (MaskLists F)] :
    (generating (R := R) (literalWeights F) %ₘ (X^(extensionDegree n m) - C a)).coeff
      (digitCode (targetDigits n m)) =
      (Fintype.card (SatAssignments (clauseTally F)) : R) := by
  rw [generating_no_wrap _ _ _ (no_wrap_degree F).1]
  exact coefficient_cnf_count F

#print axioms all_items_bounded
#print axioms literalWeights_sum_lt
#print axioms target_lt
#print axioms decimal_bound_binary
#print axioms no_wrap_degree
#print axioms cnf_quotient_coefficient
end ATG.PaperIVCoordinate1077
