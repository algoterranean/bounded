import LiteralCollection2845
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval push)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)

-- Original verdict certificate context [w,e,d,z,z,...]. Normalize
-- to the exact counterexample context [w,z,d,e,zero,...].
def verdictPerm2845 : TS
  | 0=>.var 0
  | 1=>.var 3
  | 2=>.var 2
  | _=>.var 1

def verdictMatrix2845 (sign:Bool):DFormula:=
  substF verdictPerm2845 (sigma_verdict sign).matrix

def eitherMatrix2845:DFormula:=dor (verdictMatrix2845 true) (verdictMatrix2845 false)

def verdictBounded2845 (sign:Bool):Bounded (verdictMatrix2845 sign):=
  .subst _ (sigma_verdict sign).bounded
def eitherBounded2845:Bounded eitherMatrix2845:=
  .or (verdictBounded2845 true) (verdictBounded2845 false)

theorem verdictPermEnv2845 (e d z w:A.α):
    Arithmetic.envT A (matrixEnv2829 A e d z w) verdictPerm2845=
      push w (push e (push d (fun _=>z))):=by
  funext i;rcases i with _|_|_|i <;> rfl

include P in
theorem badCertExact2845 (e d z:A.α):
    NumericBad A P e d z↔∃w,feval A (matrixEnv2829 A e d z w) (verdictMatrix2845 true):=by
  have h:=actual_numericBad_sigma1 A P (push e (push d (fun _=>z)))
  change NumericBad A P e d z↔_ at h
  apply h.trans
  apply exists_congr
  intro w
  rw [verdictMatrix2845,Arithmetic.substF_eval,verdictPermEnv2845]

include P in
theorem goodCertExact2845 (e d z:A.α):
    ¬NumericBad A P e d z↔∃w,feval A (matrixEnv2829 A e d z w) (verdictMatrix2845 false):=by
  have h:=actual_numericGood_sigma1 A P (push e (push d (fun _=>z)))
  change ¬NumericBad A P e d z↔_ at h
  apply h.trans
  apply exists_congr
  intro w
  rw [verdictMatrix2845,Arithmetic.substF_eval,verdictPermEnv2845]

include P in
theorem bothSignTotal2845 (e d z:A.α):∃w,feval A (matrixEnv2829 A e d z w) eitherMatrix2845:=by
  by_cases hb:NumericBad A P e d z
  · obtain ⟨w,hw⟩:=(badCertExact2845 A P e d z).mp hb
    exact ⟨w,(Arithmetic.dor_eval _ _ _ _).mpr (Or.inl hw)⟩
  · obtain ⟨w,hw⟩:=(goodCertExact2845 A P e d z).mp hb
    exact ⟨w,(Arithmetic.dor_eval _ _ _ _).mpr (Or.inr hw)⟩

-- Exact bridge from the literal conventional Pi2 matrix to raw Bad
-- certificates. Positive-degree guard is essential for the converse.
include P in
theorem counterexampleExact2845 (e d z w:A.α):
    counterexampleRel2821 A e d z w↔
      ¬leP A (oneA A) d∨feval A (matrixEnv2829 A e d z w) (verdictMatrix2845 true):=by
  unfold counterexampleRel2821 pureSigma2Matrix2813
  rw [Arithmetic.dand_eval,dle_eval_pure]
  have he:Arithmetic.envT A (matrixEnv2829 A e d z w) sigma2Map2813=
    Arithmetic.envT A (matrixEnv2829 A e d z w) verdictPerm2845:=by
    rfl
  change (¬(leP A (oneA A) d ∧ ¬feval A (matrixEnv2829 A e d z w) (substF sigma2Map2813 (sigma_verdict true).matrix)))↔_
  rw [verdictMatrix2845,Arithmetic.substF_eval,Arithmetic.substF_eval,he]
  classical
  tauto

include P in
theorem rawBadCertBound2845 (e d N:A.α):
    ∃B,∀z,ltP A z N→NumericBad A P e d z→
      ∃w,ltP A w B ∧ counterexampleRel2821 A e d z w:=by
  obtain ⟨B,hB⟩:=collectionTotal2845 A P eitherMatrix2845 e d (bothSignTotal2845 A P e d) N
  refine ⟨B,?_⟩
  intro z hz hbad
  obtain ⟨w,hw,hf⟩:=hB z hz
  rcases (Arithmetic.dor_eval _ _ _ _).mp hf with hpos|hneg
  · exact ⟨w,hw,(counterexampleExact2845 A P e d z w).mpr (Or.inr hpos)⟩
  · exact False.elim (((goodCertExact2845 A P e d z).mpr ⟨w,hneg⟩) hbad)

#print axioms eitherBounded2845
#print axioms badCertExact2845
#print axioms goodCertExact2845
#print axioms bothSignTotal2845
#print axioms counterexampleExact2845
#print axioms rawBadCertBound2845
end ATG.PAResearch.L2781
