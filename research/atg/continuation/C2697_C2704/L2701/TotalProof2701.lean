import TotalPR2701
import ActualProofFormula2693
namespace ATG.PAResearch.L2701
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open ATG.PAResearch.L2693 ATG.PAResearch.L2677 ATG.PAResearch.L2653
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Choose from the stronger graph existence theorem. The L2693 chosen
-- graph had only standard exactness as its selection condition; this new
-- choice strengthens the property and is NOT assumed definitionally equal.
noncomputable def totalCheckerGraph:StandardGraph checkerNat:=
  Classical.choose (actual_PR_total_graph checkerNat checkerNat_PR)
theorem totalCheckerGraph_total:ModelTotal totalCheckerGraph:=
  Classical.choose_spec (actual_PR_total_graph checkerNat checkerNat_PR)

noncomputable def TotalAccept:DFormula:=
  .ex (dand (pairAt (.var 1) (.var 2) (.var 0))
    (graphAt totalCheckerGraph (.var 0) (.succ .zero)))

-- Rejection means the unique output is not 1 (not artificially required
-- to be 0 in a nonstandard model). This is also a positive Sigma1 formula.
noncomputable def TotalReject:DFormula:=
  .ex (.ex (dand (pairAt (.var 2) (.var 3) (.var 1))
    (dand (graphAt totalCheckerGraph (.var 1) (.var 0)) (.neg (.eq (.var 0) (.succ .zero))))))

noncomputable def TotalAccept_sigma:Sigma TotalAccept:=
  sigma_ex (sigma_and (pairAt_sigma _ _ _) (graphAt_sigma totalCheckerGraph _ _))
noncomputable def TotalReject_sigma:Sigma TotalReject:=
  sigma_ex (sigma_ex (sigma_and (pairAt_sigma _ _ _) (sigma_and
    (graphAt_sigma totalCheckerGraph _ _) (sigma_of_bounded (.neg (.eq _ _))))))

theorem TotalAccept_model (A:Arithmetic.{0}) {h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ totalCheckerGraph.form↔ρ 1=h (ρ 0)) (ρ:A.Env):
    feval A ρ TotalAccept↔A.succ A.zero=h (pairVal A (ρ 0) (ρ 1)):=by
  change (∃n,feval A (push n ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_model_value,graphAt_model A H]
  change (∃n,n=pairVal A (ρ 0) (ρ 1)∧A.succ A.zero=h n)↔_
  constructor
  · rintro ⟨n,rfl,hp⟩;exact hp
  · intro hp;exact ⟨_,rfl,hp⟩

theorem TotalReject_model (A:Arithmetic.{0}) {h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ totalCheckerGraph.form↔ρ 1=h (ρ 0)) (ρ:A.Env):
    feval A ρ TotalReject↔¬A.succ A.zero=h (pairVal A (ρ 0) (ρ 1)):=by
  change (∃n y,feval A (push y (push n ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_model_value,graphAt_model A H]
  change (∃n y,n=pairVal A (ρ 0) (ρ 1)∧y=h n∧¬y=A.succ A.zero)↔_
  constructor
  · rintro ⟨n,y,rfl,rfl,hn⟩ he;exact hn he.symm
  · intro hn;exact ⟨_,_,rfl,rfl,fun he=>hn he.symm⟩

theorem TotalComplement (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ TotalReject↔¬feval A ρ TotalAccept:=by
  obtain ⟨h,H⟩:=totalCheckerGraph_total A P
  rw [TotalAccept_model A H,TotalReject_model A H]

theorem TotalAccept_standard (ρ:Nat→Nat):
    feval StandardNat ρ TotalAccept↔numericProof (ρ 0) (ρ 1)=true:=by
  change (∃n:Nat,feval StandardNat (push n ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_exact,graphAt_exact]
  change (∃n:Nat,n=Nat.pair (ρ 0) (ρ 1)∧1=checkerNat n)↔_
  simp [checkerNat]

theorem TotalReject_standard (ρ:Nat→Nat):
    feval StandardNat ρ TotalReject↔numericProof (ρ 0) (ρ 1)=false:=by
  rw [TotalComplement StandardNat StandardNat_PA,TotalAccept_standard]
  cases numericProof (ρ 0) (ρ 1) <;> decide

-- Numeralwise positive and negative correctness in every PA model:
-- positive Σ1 certificate for one side, genuine all-model exclusivity
-- gives the other side's negation.
theorem TotalAccept_numerals (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:Nat→Nat):
    feval A (standardEnv A ρ) TotalAccept↔numericProof (ρ 0) (ρ 1)=true:=by
  constructor
  · intro he
    cases hn:numericProof (ρ 0) (ρ 1) with
    | true=>rfl
    | false=>
      have hr:=sigma_standard_upward A P TotalReject_sigma ρ ((TotalReject_standard ρ).mpr hn)
      exact False.elim ((TotalComplement A P _).mp hr he)
  · intro h;exact sigma_standard_upward A P TotalAccept_sigma ρ ((TotalAccept_standard ρ).mpr h)

theorem TotalReject_numerals (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:Nat→Nat):
    feval A (standardEnv A ρ) TotalReject↔numericProof (ρ 0) (ρ 1)=false:=by
  rw [TotalComplement A P,TotalAccept_numerals A P]
  cases numericProof (ρ 0) (ρ 1) <;> decide

#print axioms totalCheckerGraph_total
#print axioms TotalAccept_sigma
#print axioms TotalReject_sigma
#print axioms TotalComplement
#print axioms TotalAccept_standard
#print axioms TotalAccept_numerals
#print axioms TotalReject_numerals
end ATG.PAResearch.L2701
