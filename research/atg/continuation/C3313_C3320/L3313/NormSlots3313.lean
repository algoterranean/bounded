import Explosion3305
import NormalizedHBL2789
namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2621
open ATG.PAResearch.L2781 ATG.PAResearch.L2709 ATG.PAResearch.L2717
open Arithmetic (feval push)
set_option maxHeartbeats 3000000
attribute [local irreducible] normMatrix2789
local notation "contr" => ATG.PAResearch.L2693.contradictionFormula
-- The actual normalized Sigma witness matrix with the contradiction
-- numeral substituted under its witness binder.
noncomputable def normContrMatrix3313:DFormula:=
  substF (under (oneMap (PATerm.numeral (gnumDF contr)))) normMatrix2789
noncomputable def normContrBound3313:Bounded normContrMatrix3313:=
  .subst _ normMatrixBound2789
theorem normContrLiteral3313:
    normOf2797 contr = .ex normContrMatrix3313:=rfl
-- Numerically bounded slots for the normalized proof witness (not
-- asserting FP decision of this bounded arithmetic matrix).
noncomputable def normSlot3313:DFormula:=
  dexBelow (.var 0) normContrMatrix3313
noncomputable def normSlotBound3313:Bounded normSlot3313:=.ex _ normContrBound3313
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
include P in
theorem normSlotModel3313(ρ:A.Env):
    feval A ρ normSlot3313↔
      ∃w,ltP A w (ρ 0)∧feval A (push w ρ) normContrMatrix3313:=by
  unfold normSlot3313
  exact pure_dex A P ρ _ _
-- For the same fixed environment, existence of any normalized
-- contradiction certificate gives a finite numerical slot containing
-- it, and the SAME certificate fits every later larger slot.
include P in
theorem normSlotCofinal3313(ρ:A.Env):
    feval A ρ (normOf2797 contr)↔
    ∃K,∀N,leP A K N→∃w,ltP A w N∧feval A (push w ρ) normContrMatrix3313:=by
  rw [normContrLiteral3313]
  change (∃w,feval A (push w ρ) normContrMatrix3313)↔_
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨A.succ w,fun N hN=>⟨w,lt_le_trans A C _ _ _ (lt_self_succ A C _) hN,hw⟩⟩
  · rintro ⟨K,hK⟩
    obtain ⟨w,_,hw⟩:=hK K (le_refl A C _)
    exact ⟨w,hw⟩
#print axioms normContrLiteral3313
#print axioms normSlotModel3313
#print axioms normSlotCofinal3313
end ATG.PAResearch.L3313

namespace ATG.PAResearch.L3313
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2621
open ATG.PAResearch.L2781 ATG.PAResearch.L2717
open Arithmetic (feval push)
attribute [local irreducible] normMatrix2789
variable (A:Arithmetic.{0})
theorem normContrMatrixLocal3313(w:A.α)(ρ σ:A.Env):
    feval A (push w ρ) normContrMatrix3313↔
    feval A (push w σ) normContrMatrix3313:=by
  unfold normContrMatrix3313
  rw [Arithmetic.substF_eval,Arithmetic.substF_eval]
  have hm:Arithmetic.envT A (push w ρ) (under (oneMap (PATerm.numeral (gnumDF ATG.PAResearch.L2693.contradictionFormula)))) =
      Arithmetic.envT A (push w σ) (under (oneMap (PATerm.numeral (gnumDF ATG.PAResearch.L2693.contradictionFormula)))) := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>
      change Arithmetic.teval A (push w ρ) (liftT (oneMap _ i)) =
        Arithmetic.teval A (push w σ) (liftT (oneMap _ i))
      rw [Arithmetic.liftT_eval,Arithmetic.liftT_eval]
      cases i with
      | zero=>simp [oneMap,numeralM_eval]
      | succ i=>rfl
  rw [hm]
#print axioms normContrMatrixLocal3313
end ATG.PAResearch.L3313
