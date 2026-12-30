import SigmaCompleteness2813
import Native2653
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2589
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2653 ATG.PAResearch.L2717
open Arithmetic (feval push teval)
set_option maxHeartbeats 4000000

-- Historical Sigma2Native2621 normalization replayed against the
-- identical literal PA TDec formula and actual arithmetic Bad graph.
def sigma2Map2813 : TS
  | 0=>.var 0
  | 1=>.var 3
  | 2=>.var 2
  | _=>.var 1

def pureSigma2Matrix2813:DFormula:=
  dand (dle (.succ .zero) (.var 2))
    (.neg (substF sigma2Map2813 (sigma_verdict true).matrix))
def PA_PureSigma22813:DFormula:=.ex (.ex (.all (.all pureSigma2Matrix2813)))
def PA_PurePi22813:DFormula:=.all (.all (.ex (.ex (.neg pureSigma2Matrix2813))))

noncomputable def matrixBound2813:Bounded pureSigma2Matrix2813:=
  .and (.le _ _) (.neg (.subst _ (sigma_verdict true).bounded))
theorem sigma2MatrixClosed2813:FBound2805 4 pureSigma2Matrix2813:=by
  have hmap:∀i,TBound2805 4 (sigma2Map2813 i):=by
    intro i
    rcases i with _|_|_|i <;> exact (by first | exact (by omega : 0<4) | exact (by omega : 3<4) | exact (by omega : 2<4) | exact (by omega : 1<4))
  have h1:=substF_allbound2805 hmap (sigma_verdict true).matrix
  have h2:FBound2805 4 (dle (.succ .zero) (.var 2)):=by
    -- dle is a literal existential addition equation.
    change FBound2805 4 (.ex (.eq _ _))
    exact ⟨⟨trivial,by change 0<5;omega⟩,by change 3<5;omega⟩
  exact ⟨h2,h1⟩

theorem pureSigma2Closed2813:FBound2805 0 PA_PureSigma22813:=sigma2MatrixClosed2813
theorem purePi2Closed2813:FBound2805 0 PA_PurePi22813:=sigma2MatrixClosed2813

variable (A:Arithmetic.{0})(P:ModelsPA A)
include P in
theorem actual_PA_pureSigma2_2813 (ρ:A.Env):feval A ρ PA_TDec↔feval A ρ PA_PureSigma22813:=by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  unfold PA_PureSigma22813 pureSigma2Matrix2813
  change (∃e d,leP A (oneA A) d∧∀z,¬NumericBad A P e d z)↔
    (∃e d,∀z w,feval A (push w (push z (push d (push e ρ)))) (dand _ _))
  have he(e d z w:A.α):Arithmetic.envT A (push w (push z (push d (push e ρ)))) sigma2Map2813=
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

theorem actual_PA_purePi2_2813 (ρ:A.Env):feval A ρ PA_PurePi22813↔¬feval A ρ PA_PureSigma22813:=by
  classical
  change (∀e d,∃z w,¬feval A (push w (push z (push d (push e ρ)))) pureSigma2Matrix2813) ↔
    ¬(∃e d,∀z w,feval A (push w (push z (push d (push e ρ)))) pureSigma2Matrix2813)
  push_neg
  rfl

theorem standard_Sigma2_2813 (ρ:Nat→Nat):feval StandardNat ρ PA_PureSigma22813↔PNP.Complexity.PeqNP:=
  (actual_PA_pureSigma2_2813 StandardNat StandardNat_PA ρ).symm.trans (standard_named_PeqNP ρ)
theorem standard_Pi2_2813 (ρ:Nat→Nat):feval StandardNat ρ PA_PurePi22813↔¬PNP.Complexity.PeqNP:=
  (actual_PA_purePi2_2813 StandardNat ρ).trans (not_congr (standard_Sigma2_2813 ρ))

#print axioms matrixBound2813
#print axioms sigma2MatrixClosed2813
#print axioms pureSigma2Closed2813
#print axioms purePi2Closed2813
#print axioms actual_PA_pureSigma2_2813
#print axioms actual_PA_purePi2_2813
#print axioms standard_Sigma2_2813
#print axioms standard_Pi2_2813
end ATG.PAResearch.L2781
