import GuardedNumericProofRows
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section
theorem rowNumeric_exact (A : List Nat) (xs : List Nat) :
    rowNumeric A xs=(conditionCheck A (decodeRule xs),
      (decodeRule xs).premises.map judgmentCode,judgmentCode (decodeRule xs).conclusion) := by
  unfold rowNumeric decodeRule
  generalize hk:xs.getD 0 0=k
  by_cases hlt : k<30
  · interval_cases k <;> simp [ProofRule.premises,ProofRule.conclusion,
      conditionCheck,contextCode,judgmentCode,wireJudg,subsetCheck,canonContext_exact,
      canonFullCode_exact,canonBoundCode_exact,canonTermCode_exact,weakNCtx_exact,weakSCtx_exact,
      weakNCode_exact,weakSCode_exact,instNCode_exact,instSCode_exact,expandCode,godelFull,godelBound,eqN,eqS,tag0]
  · have hge : 30≤k := by omega
    rcases Nat.exists_eq_add_of_le hge with ⟨n,rfl⟩
    have h0 : ∀ j<30, xs.getD 0 0≠j := by intro j hj; omega
    simp [rowNumeric,decodeRule,hk,ProofRule.premises,ProofRule.conclusion,conditionCheck,contextCode,
      judgmentCode,wireJudg,godelFull,show 30+n≠0 by omega,show 30+n≠1 by omega,
      show 30+n≠2 by omega,show 30+n≠3 by omega,show 30+n≠4 by omega,show 30+n≠5 by omega,
      show 30+n≠6 by omega,show 30+n≠7 by omega,show 30+n≠8 by omega,show 30+n≠9 by omega,
      show 30+n≠10 by omega,show 30+n≠11 by omega,show 30+n≠12 by omega,show 30+n≠13 by omega,
      show 30+n≠14 by omega,show 30+n≠15 by omega,show 30+n≠16 by omega,show 30+n≠17 by omega,
      show 30+n≠18 by omega,show 30+n≠19 by omega,show 30+n≠20 by omega,show 30+n≠21 by omega,
      show 30+n≠22 by omega,show 30+n≠23 by omega,show 30+n≠24 by omega,show 30+n≠25 by omega,
      show 30+n≠26 by omega,show 30+n≠27 by omega,show 30+n≠28 by omega,show 30+n≠29 by omega]

#print axioms rowNumeric_exact
end
end ATG.GuardedResourcePrograms
