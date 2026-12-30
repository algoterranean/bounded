import MajorantGuard2837
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2709
open Arithmetic (feval)
set_option maxHeartbeats 1000000

theorem truthMajorantProof2837 (hc:HilbertComplete2805){g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G):
    Nonempty (HilbertPA (.imp (majorantGuard2837 G pureSigma2Matrix2813) (.neg PA_TDec))):=
  hc _ (fun A P ρ=>majorantGuardImpliesNegative2837 A P G hG ρ)

theorem trueMajorantExcludesPositive2837 {g:Nat→Nat}(G:StandardGraph g)(hG:ModelTotal G)
    (hg:∀e d:Nat,∃k≤g (Nat.pair e d),codedWitness2829 k (e,d))
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(hD:feval A ρ PA_TDec):
    (∀σ:A.Env,¬feval A σ (majorantGuard2837 G pureSigma2Matrix2813)) ∧
      (∀σ:Nat→Nat,feval StandardNat σ (majorantGuard2837 G pureSigma2Matrix2813)):=by
  constructor
  · intro σ hGtrue
    exact (majorantGuardImpliesNegative2837 A P G hG ρ
      -- all five free slots are quantified, and model theorem has no tail dependence
      ((majorantGuardModel2837 A P G _ ρ).mpr
        ((majorantGuardModel2837 A P G _ σ).mp hGtrue))) hD
  · intro σ
    exact (majorantGuardStandard2837 G σ).mpr hg

#print axioms truthMajorantProof2837
#print axioms trueMajorantExcludesPositive2837
end ATG.PAResearch.L2781
