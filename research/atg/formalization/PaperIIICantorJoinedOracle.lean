import PaperIIICantorOracleUpper

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open scoped Computability
noncomputable section

/-- Ordinary computable tagged join of the selection and the universal
halting set. Tags other than zero are the halting oracle. -/
def joinedOracle (S:Set Nat) : Nat→.Nat :=
  fun n=>if n.unpair.1=0 then setOracle S n.unpair.2 else haltingOracle n.unpair.2

theorem selection_joined (S:Set Nat) : setOracle S ≤ᵀ joinedOracle S := by
  have h:=primitive_oracle_comp (g:=joinedOracle S)
    (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)
  convert h using 1
  funext n
  simp [joinedOracle,Nat.unpair_pair]

theorem halting_joined (S:Set Nat) : haltingOracle ≤ᵀ joinedOracle S := by
  have h:=primitive_oracle_comp (g:=joinedOracle S)
    (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)
  convert h using 1
  funext n
  simp [joinedOracle,Nat.unpair_pair]

theorem family_oracle_join {S:Set Nat} {f:Nat→.Nat} (h:RecursiveIn (oracleFamily S) f) :
    f ≤ᵀ joinedOracle S := by
  induction h with repeat {constructor}
  | oracle g hg=>
    simp [oracleFamily] at hg
    rcases hg with rfl|rfl
    · exact selection_joined S
    · exact halting_joined S
  | pair _ _ h₁ h₂=>exact RecursiveIn.pair h₁ h₂
  | comp _ _ h₁ h₂=>exact RecursiveIn.comp h₁ h₂
  | prec _ _ h₁ h₂=>exact RecursiveIn.prec h₁ h₂
  | rfind _ h₁=>exact RecursiveIn.rfind h₁

/-- Exact two sides proved for the real closed theorem set:
S ≤T F(A_S) ≤T S ⊕ H. The additional H ≤T F(A_S) requires
representability of arbitrary halting histories in the old language,
and is not claimed here. -/
theorem cantorFiber_degree_sandwich (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (S:Set Nat) :
    (setOracle S ≤ᵀ theoremOracle (cantorFiberTheory p q S)) ∧
    (theoremOracle (cantorFiberTheory p q S) ≤ᵀ joinedOracle S) :=
  ⟨cantorFiber_selection_turing_lower p q hpq S,
    family_oracle_join (cantorFiber_theorem_upper p q hpq S)⟩

#print axioms selection_joined
#print axioms halting_joined
#print axioms family_oracle_join
#print axioms cantorFiber_degree_sandwich
end
end ATG.GuardedResourcePrograms
