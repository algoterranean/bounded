import FamilyBridge3313
import GodelConsequences2805
namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2709 ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293
open Arithmetic (feval teval)
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
attribute [local irreducible] familyTimeoutD3313 normCon2797 normOf2797 normContrMatrix3313
def fixedFamilyTimeout3313(G:DFormula)(t:PATerm):DFormula:=
  substF (fun _=>t) (familyTimeoutD3313 G)
theorem fixedFamilyClosed3313(G:DFormula)(t:PATerm)(ht:TBound2805 0 t):
    FBound2805 0 (fixedFamilyTimeout3313 G t):=by
  unfold fixedFamilyTimeout3313
  exact substF_allbound2805 (fun _=>ht) _
theorem normConLocal3313(A:Arithmetic.{0})(ρ σ:A.Env):
    feval A ρ normCon2797↔feval A σ normCon2797:=by
  unfold normCon2797
  rw [normContrLiteral3313]
  change (¬∃w,feval A (Arithmetic.push w ρ) normContrMatrix3313)↔
    (¬∃w,feval A (Arithmetic.push w σ) normContrMatrix3313)
  exact not_congr (exists_congr (fun w=>normContrMatrixLocal3313 A w ρ σ))

theorem fixedFamilyConExact3313(G:DFormula)(t:PATerm)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)
    (hv:NumericValid A P (teval A ρ t))
    (hgen:∀N,∃F,feval A (familyEnv3313 A F N) G∧F≠A.zero)
    (huniq:∀N F F',feval A (familyEnv3313 A F N) G→feval A (familyEnv3313 A F' N) G→F=F')
    (htotal:Total3293 A P (teval A ρ t))
    (hfast:FamilyFast3313 A P G (teval A ρ t))(hslow:FamilySlow3313 A P G (teval A ρ t)):
    feval A ρ (fixedFamilyTimeout3313 G t)↔feval A ρ normCon2797:=by
  unfold fixedFamilyTimeout3313
  rw [Arithmetic.substF_eval]
  exact (familyConCalibration3313 A P G (teval A ρ t) hv hgen huniq htotal hfast hslow).trans (normConLocal3313 A _ _)
-- The all-model compiler obligations must be demonstrated for one actual
-- code and one actual literal family before this theorem applies.
theorem familyIndependence3313(hc:HilbertComplete2805)(G:DFormula)(t:PATerm)
    (h:∀(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env),
      feval A ρ (fixedFamilyTimeout3313 G t)↔feval A ρ normCon2797):
    ¬Nonempty (HilbertPA (fixedFamilyTimeout3313 G t))∧
      ¬Nonempty (HilbertPA (.neg (fixedFamilyTimeout3313 G t))) := by
  constructor
  · rintro ⟨p⟩
    exact norm_con_unprovable2805 hc (hc _ (fun A P ρ=>(h A P ρ).mp (hilbert_sound2805 A P ρ p)))
  · rintro ⟨p⟩
    exact normCon_not_refutable (hc _ (fun A P ρ=>fun hn=>(hilbert_sound2805 A P ρ p) ((h A P ρ).mpr hn)))
#print axioms fixedFamilyClosed3313
#print axioms normConLocal3313
#print axioms fixedFamilyConExact3313
#print axioms familyIndependence3313
end ATG.PAResearch.L3313
