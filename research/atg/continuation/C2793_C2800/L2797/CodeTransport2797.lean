import NormalizedLaws2797
import NestedLiteral2773
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2653 ATG.PAResearch.L2645
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)

include P in
theorem numRel_embed_code (n:Nat):
    NumRel A P (standardEmbed A n) (standardEmbed A (gnumTerm (PATerm.numeral n))):=by
  induction n with
  | zero=>exact (numRel_zero A P _).mpr rfl
  | succ n ih=>
    change NumRel A P (A.succ (standardEmbed A n)) _
    apply (numRel_succ A P _ _).mpr
    refine ⟨_,ih,?_⟩
    change standardEmbed A (5*gnumTerm (PATerm.numeral n)+2)=_
    unfold succCodeM
    rw [numM_embed,numM_embed,embed_mul A P,embed_add A P]

def fixedEnv (x:Nat):Nat→Nat:=fun i=>if i=0 then gnumTerm (PATerm.numeral x) else 1

theorem genericCode_eval (p:DFormula)(ρ:A.Env):
    teval A ρ (formT normCodeEnv2797 0 p) =
    formM A (push (ρ 0) (fun _=>zeroCodeM A)) 0 p:=by
  rw [form_eval]
  congr 1
  funext i
  cases i <;> rfl

theorem genericCode_standard (p:DFormula)(x:Nat):
    teval StandardNat (fixedEnv x) (formT normCodeEnv2797 0 p)=gnumDF (substF (oneMap (PATerm.numeral x)) p):=by
  rw [genericCode_eval]
  have henv:push (fixedEnv x 0) (fun _=>zeroCodeM StandardNat)=
      (fun i=>gnumTerm (PATerm.numeral (if i=0 then x else 0))):=by
    funext i
    cases i <;> rfl
  rw [henv,form_standard]
  apply congrArg gnumDF
  apply congrArg (fun s => substF s p)
  funext i
  cases i <;> rfl

include P in
theorem genericCode_embed (p:DFormula)(x:Nat):
    formM A (push (standardEmbed A (gnumTerm (PATerm.numeral x)))
      (fun _=>zeroCodeM A)) 0 p =
      standardEmbed A (gnumDF (substF (oneMap (PATerm.numeral x)) p)):=by
  have h:=term_embed A P (fixedEnv x) (formT normCodeEnv2797 0 p)
  rw [←(standard_term_eval (formT normCodeEnv2797 0 p) (fixedEnv x)),genericCode_standard] at h
  rw [genericCode_eval] at h
  exact h

theorem normCode_standard (x:Nat):
    teval StandardNat (fixedEnv x) normCodeT2797=gnumDF (normAt2797 (PATerm.numeral x)):=
  genericCode_standard normProv2789 x

include P in
theorem normCode_embed (x:Nat):
    formM A (push (standardEmbed A (gnumTerm (PATerm.numeral x)))
      (fun _=>zeroCodeM A)) 0 normProv2789 =
      standardEmbed A (gnumDF (normAt2797 (PATerm.numeral x))):=
  genericCode_embed A P normProv2789 x


#print axioms numRel_embed_code
#print axioms genericCode_eval
#print axioms genericCode_standard
#print axioms genericCode_embed
#print axioms normCode_standard
#print axioms normCode_embed
end ATG.PAResearch.L2781
