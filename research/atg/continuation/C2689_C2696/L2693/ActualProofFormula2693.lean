import PRGraphRec2693
import Dispatcher2693
import NumeralAbs2653
namespace ATG.PAResearch.L2693
open PNP.Meta.PA Primrec ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2677 ATG.PAResearch.L2645
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def checkerNat (n:Nat):Nat:=if numericProof n.unpair.1 n.unpair.2 then 1 else 0
theorem checkerNat_PR:Nat.Primrec checkerNat:=by
  apply (Primrec₂.unpaired'.mpr ((Primrec.cond (Primrec₂.uncurry.mpr numericProof_PR)
    (const 1) (const 0)).to₂)).of_eq
  intro n
  unfold checkerNat Nat.unpaired
  simp only [Function.uncurry]
  cases numericProof n.unpair.1 n.unpair.2 <;> rfl

noncomputable def checkerGraph : StandardGraph checkerNat:=
  Classical.choice (actual_PR_graph checkerNat checkerNat_PR)

noncomputable def checkD (b:Nat) : DFormula:=
  .ex (dand (pairAt (.var 1) (.var 2) (.var 0))
    (graphAt checkerGraph (.var 0) (PATerm.numeral b)))

noncomputable def checkD_sigma (b:Nat):Sigma (checkD b):=
  sigma_ex (sigma_and (pairAt_sigma _ _ _) (graphAt_sigma checkerGraph _ _))

theorem std_num (ρ:Nat→Nat) (n:Nat):teval StandardNat ρ (PATerm.numeral n)=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih

theorem checkD_standard (b:Nat) (ρ:Nat→Nat):
    feval StandardNat ρ (checkD b)↔b=checkerNat (Nat.pair (ρ 0) (ρ 1)):=by
  change (∃ n:Nat,feval StandardNat (push n ρ) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,pairAt_exact,graphAt_exact,std_num]
  change (∃ n:Nat,n=Nat.pair (ρ 0) (ρ 1)∧b=checkerNat n)↔_
  constructor
  · rintro ⟨n,rfl,h⟩;exact h
  · intro h;exact ⟨_,rfl,h⟩

noncomputable def ProofD:DFormula:=checkD 1
noncomputable def RejectD:DFormula:=checkD 0
theorem proofD_standard (ρ:Nat→Nat):
    feval StandardNat ρ ProofD↔numericProof (ρ 0) (ρ 1)=true:=by
  rw [ProofD,checkD_standard]
  cases he:numericProof (ρ 0) (ρ 1) <;> simp [checkerNat,he]
theorem rejectD_standard (ρ:Nat→Nat):
    feval StandardNat ρ RejectD↔numericProof (ρ 0) (ρ 1)=false:=by
  rw [RejectD,checkD_standard]
  cases he:numericProof (ρ 0) (ρ 1) <;> simp [checkerNat,he]

def contradictionFormula : DFormula:=.eq (.succ .zero) .zero

-- This is the literal candidate-calculus consistency sentence.
-- No identification with conventional full PA Con before completeness
-- and HBL derivability conditions are independently verified.
noncomputable def ConCandidate:DFormula:=
  .all (.neg (substF (args2 (.var 0) (PATerm.numeral (gnumDF contradictionFormula))) ProofD))

theorem candidate_consistent_standard (ρ:Nat→Nat):
    feval StandardNat ρ ConCandidate:=by
  change ∀p:Nat,¬feval StandardNat (push p ρ)
    (substF (args2 (.var 0) (PATerm.numeral (gnumDF contradictionFormula))) ProofD)
  intro p h
  rw [Arithmetic.substF_eval,proofD_standard] at h
  change numericProof p (teval StandardNat (push p ρ) (PATerm.numeral (gnumDF contradictionFormula)))=true at h
  rw [std_num] at h
  obtain ⟨proof⟩:=(numericProof_iff contradictionFormula).mp ⟨p,h⟩
  have hfalse:=paProof_sound StandardNat StandardNat_PA proof (fun _=>(0:Nat))
  exact Nat.succ_ne_zero 0 hfalse

-- Numeralwise acceptance and rejection certificates transfer into every
-- genuine PA model, because each positive graph statement is literal Sigma1.
open ATG.PAResearch.L2653 in
theorem accepted_numerals_all_PA (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:Nat→Nat)
    (h:numericProof (ρ 0) (ρ 1)=true):
    feval A (standardEnv A ρ) ProofD:=
  sigma_standard_upward A P (checkD_sigma 1) ρ ((proofD_standard ρ).mpr h)

open ATG.PAResearch.L2653 in
theorem rejected_numerals_all_PA (A:Arithmetic.{0}) (P:ModelsPA A) (ρ:Nat→Nat)
    (h:numericProof (ρ 0) (ρ 1)=false):
    feval A (standardEnv A ρ) RejectD:=
  sigma_standard_upward A P (checkD_sigma 0) ρ ((rejectD_standard ρ).mpr h)

#print axioms accepted_numerals_all_PA
#print axioms rejected_numerals_all_PA
#print axioms checkerNat_PR
#print axioms checkerGraph
#print axioms checkD_sigma
#print axioms proofD_standard
#print axioms rejectD_standard
#print axioms candidate_consistent_standard
end ATG.PAResearch.L2693
