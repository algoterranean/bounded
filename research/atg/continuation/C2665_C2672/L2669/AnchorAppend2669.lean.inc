
namespace ATG.PAResearch.L2669
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589 ATG.PAResearch.L2605 ATG.PAResearch.L2621 ATG.PAResearch.L2653
open Arithmetic (feval push)
open ATG.PaperII
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The valid physical raw CNF consisting of a single empty clause:
-- open, close, marker. Its little-endian marked number is 96.
def emptyClause : CNF := [[]]
def emptyClauseWord : ATG.PaperII.Word := encodeCNF emptyClause
def emptyClauseCode : Nat := 96

theorem emptyClause_valid : RawParser.parse emptyClauseWord=some emptyClause := by decide

theorem emptyClause_code_exact : ATG.BinaryPVCut.decodeBits emptyClauseWord=emptyClauseCode := by decide

-- Exact executable historical old-language arithmetic verifier, not a
-- toy Boolean SAT checker. Finite range bound comes from numeric_sat_finite.
theorem emptyClause_standard_unsat : ¬NumericSat StandardNat StandardNat_PA emptyClauseCode := by
  intro hs
  have hb: satBool emptyClauseCode=true:=(sat_bool_exact _).mpr hs
  have hn:satBool emptyClauseCode=false:=by decide
  rw [hn] at hb
  contradiction

-- Literal actual SAT false verdict has an existential/bounded certificate.
def noSatD : DFormula :=
  substF (fun i=>if i=0 then .zero else .var 0) satScanD

def noSatSigma : ATG.PAResearch.L2621.Sigma noSatD :=
  sigma_subst _ sigma_satScan

theorem noSat_exact (A:Arithmetic.{0}) (P:ModelsPA A) (z:A.α):
    feval A (fun _=>z) noSatD↔¬NumericSat A P z:=by
  let C:=core_of_literal_PA A P
  let E:=expanded A C
  rw [←feval_expanded A C]
  unfold noSatD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (fun _=>z) (fun i=>if i=0 then .zero else .var 0)=
      push A.zero (fun _=>z):=by
    funext i;cases i <;> rfl
  rw [he]
  change feval (expanded A (core_of_literal_PA A P)) (push A.zero (fun _=>z)) satScanD ↔ _
  rw [satScanD_eval A P z A.zero]
  change BoolRel A A.zero (NumericSat A P z)↔¬NumericSat A P z
  constructor
  · rintro (⟨_,h⟩|⟨h,_⟩)
    · exact False.elim (C.noZero A.zero h.symm)
    · exact h
  · intro h;exact Or.inr ⟨h,rfl⟩

-- Actual all-model PA unsatisfiable input, transferred by checked
-- Sigma1 standard-numeral upward preservation, no SAT hypothesis.
theorem emptyClause_unsat_all_PA (A:Arithmetic.{0}) (P:ModelsPA A):
    ¬NumericSat A P (standardEmbed A emptyClauseCode):=by
  have hs:feval StandardNat (fun _=>emptyClauseCode) noSatD:=
    (noSat_exact StandardNat StandardNat_PA _).mpr emptyClause_standard_unsat
  have h:=sigma_standard_upward A P noSatSigma (fun _=>emptyClauseCode) hs
  exact (noSat_exact A P _).mp h

-- A consistency trap is a literal arithmetic predicate on input that
-- becomes true when a given literal contradiction-proof predicate has
-- a witness. No specific actual PA arithmetization is assumed checked
-- by this generic theorem: Q is its proposed literal consistency guard.
-- If the trap preserves ordinary SAT in every PA model, the proposed
-- consistency sentence must already hold in every PA model.
def trapPositive (Q:DFormula) (A:Arithmetic.{0}) (P:ModelsPA A) (z:A.α):Prop :=
  NumericSat A P z ∨ ¬feval A (fun _=>A.zero) Q

theorem trap_equivalence_forces_guard (Q:DFormula)
    (h:∀(A:Arithmetic.{0}) (P:ModelsPA A),∀z:A.α,
      trapPositive Q A P z→NumericSat A P z):
    ∀A:Arithmetic.{0},ModelsPA A→feval A (fun _=>A.zero) Q:=by
  classical
  intro A P
  by_contra hn
  exact emptyClause_unsat_all_PA A P
    (h A P (standardEmbed A emptyClauseCode) (Or.inr hn))

-- More general one-anchor transfer suffices for the obstruction.
theorem trap_anchor_transport_forces_guard (Q:DFormula)
    (h:∀(M:Arithmetic.{0}) (PM:ModelsPA M),
      ¬feval M (fun _=>M.zero) Q→NumericSat M PM (standardEmbed M emptyClauseCode)):
    ∀M:Arithmetic.{0},ModelsPA M→feval M (fun _=>M.zero) Q:=by
  classical
  intro M PM
  by_contra hn
  exact emptyClause_unsat_all_PA M PM (h M PM hn)

-- Any syntactic trap compiler T producing actual native SAT instances
-- from a contradiction proof, even only at this fixed unsatisfiable
-- anchor, cannot also admit an all-model backward SAT projection unless
-- the chosen consistency guard already holds in all PA models.
theorem trap_compiler_backward_projection_forces_guard (Q:DFormula)
    (T:∀A:Arithmetic.{0},ModelsPA A→A.α→A.α)
    (htrap:∀(A:Arithmetic.{0}) (P:ModelsPA A),
      ¬feval A (fun _=>A.zero) Q→
        NumericSat A P (T A P (standardEmbed A emptyClauseCode)))
    (hback:∀(A:Arithmetic.{0}) (P:ModelsPA A),
      NumericSat A P (T A P (standardEmbed A emptyClauseCode))→
        NumericSat A P (standardEmbed A emptyClauseCode)):
    ∀A:Arithmetic.{0},ModelsPA A→feval A (fun _=>A.zero) Q :=
  trap_anchor_transport_forces_guard Q (fun A P hn=>hback A P (htrap A P hn))

#print axioms emptyClause_valid
#print axioms emptyClause_code_exact
#print axioms emptyClause_standard_unsat
#print axioms noSatSigma
#print axioms noSat_exact
#print axioms emptyClause_unsat_all_PA
#print axioms trap_equivalence_forces_guard
#print axioms trap_anchor_transport_forces_guard
#print axioms trap_compiler_backward_projection_forces_guard
end ATG.PAResearch.L2669
