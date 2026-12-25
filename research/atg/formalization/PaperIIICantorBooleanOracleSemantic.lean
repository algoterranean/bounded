import PaperIIICantorBooleanOracleBase

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedDualPrograms ATGPaperIIIActualMixedCut
open scoped Computability
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

def boolPrefixBit (S:Set Nat) (z n:Nat) : Nat :=
  1-bit (n∈S)*(1-pointDecisionBit (indexBox n) z)
def boolFoldPrefix (S:Set Nat) (z N:Nat) : Nat :=
  N.rec 1 (fun n b=>b*boolPrefixBit S z n)

theorem boolPrefix_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (z n:Nat) :
    boolPrefixBit S z n =
      bit (n∈S → mixedPointTheory p q (rationalPoint (indexBox n)) ((decodeBoolean z).formula p q)) := by
  rw [boolPrefixBit,pointDecisionBit_exact p q hpq _ (indexBox_valid n)]
  classical
  by_cases hs:n∈S <;> by_cases ht:mixedPointTheory p q (rationalPoint (indexBox n)) ((decodeBoolean z).formula p q) <;>
    simp [bit,hs,ht]

theorem boolFoldPrefix_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (z N:Nat) :
    boolFoldPrefix S z N =
      bit (∀ n<N,n∈S → mixedPointTheory p q (rationalPoint (indexBox n)) ((decodeBoolean z).formula p q)) := by
  induction N with
  | zero=>simp [boolFoldPrefix,bit]
  | succ N ih=>
    change boolFoldPrefix S z N * boolPrefixBit S z N = _
    rw [ih,boolPrefix_exact p q hpq,bit_mul]
    congr 1
    exact propext ⟨fun h n hn=>by
      by_cases hlt:n<N
      · exact h.1 n hlt
      · have : n=N:=by omega
        subst n
        exact h.2,
      fun h=>⟨fun n hn=>h n (by omega),h N (by omega)⟩⟩

theorem nativeBoolean_exact_bit (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) (z:Nat) :
    pointDecisionBit limitBox z * (pointDecisionBit otherBox z * boolFoldPrefix S z (booleanDenBound z)) =
      bit (z∈nativeBooleanTheorems p q S) := by
  rw [pointDecisionBit_exact p q hpq _ limitBox_valid,
    pointDecisionBit_exact p q hpq _ otherBox_valid,boolFoldPrefix_exact p q hpq,bit_mul,bit_mul]
  rw [limitBox_point,otherBox_point,booleanDenBound_exact]
  simp only [indexBox_point]
  congr 1
  exact propext (cantorBoolean_query_exact p q hpq S (decodeBoolean z)).symm

#print axioms boolPrefix_exact
#print axioms boolFoldPrefix_exact
#print axioms nativeBoolean_exact_bit
end
end ATG.GuardedResourcePrograms
