import LeastDelta2621
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

-- Quantifier order: ∃ e ∃ d ∀ z ∀ w. Inner context w0,z1,d2,e3.
-- The positive Bad verifier has context w0,e1,d2,z≥3.
def sigma2Map : TS
  | 0=>.var 0
  | 1=>.var 3
  | 2=>.var 2
  | _=>.var 1

def pureSigma2Matrix : DFormula :=
  dand (dle (.succ .zero) (.var 2))
    (.neg (substF sigma2Map (sigma_verdict true).matrix))
def PA_PureSigma2 : DFormula :=.ex (.ex (.all (.all pureSigma2Matrix)))

noncomputable def literalSigma2Matrix : LiteralBounded pureSigma2Matrix :=
  .and (.le _ _) (.neg (substLiteral _ (normalizeBounded (sigma_verdict true).bounded)))

variable (A:Arithmetic.{0}) (P:ModelsPA A)

include P in
theorem actual_PA_pureSigma2_iff (ρ:A.Env):
    feval A ρ PA_TDec↔feval A ρ PA_PureSigma2 := by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  unfold PA_PureSigma2 pureSigma2Matrix
  change (∃e d,leP A (oneA A) d∧∀z,¬NumericBad A P e d z)↔
    (∃e d,∀z w,feval A (push w (push z (push d (push e ρ)))) (dand _ _))
  have he(e d z w:A.α):Arithmetic.envT A (push w (push z (push d (push e ρ)))) sigma2Map=
      push w (push e (push d (fun _=>z))) := by
    funext j;rcases j with _|_|_|j <;> rfl
  constructor
  · rintro ⟨e,d,hd,h⟩
    refine ⟨e,d,fun z w=>?_⟩
    rw [Arithmetic.dand_eval,dle_eval_pure]
    refine ⟨hd,?_⟩
    change ¬feval A _ (substF _ _)
    rw [Arithmetic.substF_eval,he]
    intro hw
    exact h z ((actual_numericBad_sigma1 A P (push e (push d (fun _=>z)))).mpr ⟨w,hw⟩)
  · rintro ⟨e,d,h⟩
    have h0:=h A.zero A.zero
    rw [Arithmetic.dand_eval,dle_eval_pure] at h0
    refine ⟨e,d,h0.1,?_⟩
    intro z hz
    obtain ⟨w,hw⟩:=(actual_numericBad_sigma1 A P (push e (push d (fun _=>z)))).mp hz
    have hh:=h z w
    rw [Arithmetic.dand_eval] at hh
    have hn:=hh.2
    change ¬feval A _ (substF _ _) at hn
    rw [Arithmetic.substF_eval,he] at hn
    exact hn hw

#print axioms literalSigma2Matrix
#print axioms actual_PA_pureSigma2_iff
end ATG.PAResearch.L2621
