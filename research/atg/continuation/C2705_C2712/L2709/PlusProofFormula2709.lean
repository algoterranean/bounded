import PlusNumericExact2709
import HilbertCore2709
namespace ATG.PAResearch.L2709
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open ATG.PAResearch.L2693 ATG.PAResearch.L2677 ATG.PAResearch.L2653 ATG.PAResearch.L2701
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Separate literal total graph for the corrected classical checker.
noncomputable def plusCheckerGraph:StandardGraph checkerNatPlus:=
  Classical.choose (checkerPlus_total_graph)
theorem plusCheckerGraph_total:ModelTotal plusCheckerGraph:=
  Classical.choose_spec (checkerPlus_total_graph)

noncomputable def PlusAccept:DFormula:=
  .ex (dand (pairAt (.var 1) (.var 2) (.var 0))
    (graphAt plusCheckerGraph (.var 0) (.succ .zero)))

-- Rejection means the unique output is not 1 (not artificially required
-- to be 0 in a nonstandard model). This is also a positive Sigma1 formula.
noncomputable def PlusReject:DFormula:=
  .ex (.ex (dand (pairAt (.var 2) (.var 3) (.var 1))
    (dand (graphAt plusCheckerGraph (.var 1) (.var 0)) (.neg (.eq (.var 0) (.succ .zero))))))

noncomputable def PlusAccept_sigma:Sigma PlusAccept:=
  sigma_ex (sigma_and (pairAt_sigma _ _ _) (graphAt_sigma plusCheckerGraph _ _))
noncomputable def PlusReject_sigma:Sigma PlusReject:=
  sigma_ex (sigma_ex (sigma_and (pairAt_sigma _ _ _) (sigma_and
    (graphAt_sigma plusCheckerGraph _ _) (sigma_of_bounded (.neg (.eq _ _))))))

theorem PlusAccept_model (A:Arithmetic.{0}) {h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ plusCheckerGraph.form↔ρ 1=h (ρ 0)) (ρ:A.Env):
    feval A ρ PlusAccept↔A.succ A.zero=h (pairVal A (ρ 0) (ρ 1)):=by
  change (∃n,feval A (push n ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_model_value,graphAt_model A H]
  change (∃n,n=pairVal A (ρ 0) (ρ 1)∧A.succ A.zero=h n)↔_
  constructor
  · rintro ⟨n,rfl,hp⟩;exact hp
  · intro hp;exact ⟨_,rfl,hp⟩

theorem PlusReject_model (A:Arithmetic.{0}) {h:A.α→A.α}
    (H:∀ρ:A.Env,feval A ρ plusCheckerGraph.form↔ρ 1=h (ρ 0)) (ρ:A.Env):
    feval A ρ PlusReject↔¬A.succ A.zero=h (pairVal A (ρ 0) (ρ 1)):=by
  change (∃n y,feval A (push y (push n ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_model_value,graphAt_model A H]
  change (∃n y,n=pairVal A (ρ 0) (ρ 1)∧y=h n∧¬y=A.succ A.zero)↔_
  constructor
  · rintro ⟨n,y,rfl,rfl,hn⟩ he;exact hn he.symm
  · intro hn;exact ⟨_,_,rfl,rfl,fun he=>hn he.symm⟩

theorem PlusComplement (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:A.Env):
    feval A ρ PlusReject↔¬feval A ρ PlusAccept:=by
  obtain ⟨h,H⟩:=plusCheckerGraph_total A P
  rw [PlusAccept_model A H,PlusReject_model A H]

theorem PlusAccept_standard (ρ:Nat→Nat):
    feval StandardNat ρ PlusAccept↔numericProofPlus (ρ 0) (ρ 1)=true:=by
  change (∃n:Nat,feval StandardNat (push n ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_exact,graphAt_exact]
  change (∃n:Nat,n=Nat.pair (ρ 0) (ρ 1)∧1=checkerNatPlus n)↔_
  simp [checkerNatPlus]

theorem PlusReject_standard (ρ:Nat→Nat):
    feval StandardNat ρ PlusReject↔numericProofPlus (ρ 0) (ρ 1)=false:=by
  rw [PlusComplement StandardNat StandardNat_PA,PlusAccept_standard]
  cases numericProofPlus (ρ 0) (ρ 1) <;> decide

-- Numeralwise positive and negative correctness in every PA model:
-- positive Σ1 certificate for one side, genuine all-model exclusivity
-- gives the other side's negation.
theorem PlusAccept_numerals (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:Nat→Nat):
    feval A (standardEnv A ρ) PlusAccept↔numericProofPlus (ρ 0) (ρ 1)=true:=by
  constructor
  · intro he
    cases hn:numericProofPlus (ρ 0) (ρ 1) with
    | true=>rfl
    | false=>
      have hr:=sigma_standard_upward A P PlusReject_sigma ρ ((PlusReject_standard ρ).mpr hn)
      exact False.elim ((PlusComplement A P _).mp hr he)
  · intro h;exact sigma_standard_upward A P PlusAccept_sigma ρ ((PlusAccept_standard ρ).mpr h)

theorem PlusReject_numerals (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:Nat→Nat):
    feval A (standardEnv A ρ) PlusReject↔numericProofPlus (ρ 0) (ρ 1)=false:=by
  rw [PlusComplement A P,PlusAccept_numerals A P]
  cases numericProofPlus (ρ 0) (ρ 1) <;> decide


noncomputable def ProvPlus:DFormula:=.ex PlusAccept
noncomputable def ProvPlus_sigma:Sigma ProvPlus:=sigma_ex PlusAccept_sigma

theorem ProvPlus_standard (f:DFormula) (ρ:Nat→Nat) (hρ:ρ 0=gnumDF f):
    feval StandardNat ρ ProvPlus↔Nonempty (HilbertPA f):=by
  change (∃p:Nat,feval StandardNat (push p ρ) PlusAccept)↔_
  simp only [PlusAccept_standard]
  change (∃p:Nat,numericProofPlus p (ρ 0)=true)↔_
  rw [hρ,numericProofPlus_iff,plus_hilbert_iff]

theorem semantic_H1 (A:Arithmetic.{0}) (P:ModelsPA A) {f:DFormula}
    (p:HilbertPA f):feval A (standardEnv A (fun _=>gnumDF f)) ProvPlus:=
  sigma_standard_upward A P ProvPlus_sigma _ ((ProvPlus_standard f _ rfl).mpr ⟨p⟩)

noncomputable def ConPlus:DFormula:=
  .neg (substF (fun _=>PATerm.numeral (gnumDF contradictionFormula)) ProvPlus)

theorem ConPlus_standard (ρ:Nat→Nat):feval StandardNat ρ ConPlus:=by
  change ¬feval StandardNat ρ (substF _ ProvPlus)
  rw [Arithmetic.substF_eval]
  intro h
  have he:Arithmetic.envT StandardNat ρ (fun _=>PATerm.numeral (gnumDF contradictionFormula)) 0=gnumDF contradictionFormula:=
    std_num _ _
  obtain ⟨p⟩:=(ProvPlus_standard contradictionFormula _ he).mp h
  obtain ⟨q⟩:=hilbert_embeds p
  have hc:=paProofPlus_sound StandardNat StandardNat_PA q (fun _=>(0:Nat))
  exact Nat.succ_ne_zero 0 hc

#print axioms ProvPlus_standard
#print axioms semantic_H1
#print axioms ConPlus_standard
#print axioms plusCheckerGraph_total
#print axioms PlusAccept_sigma
#print axioms PlusReject_sigma
#print axioms PlusComplement
#print axioms PlusAccept_standard
#print axioms PlusAccept_numerals
#print axioms PlusReject_numerals
end ATG.PAResearch.L2709
