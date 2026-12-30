import TermSubClosure2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2549 ATG.PAResearch.L2693 ATG.PAResearch.L2701 ATG.PAResearch.L2717
open ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Paired quantifier-free formula-code substitution. Env [v,u,k,a,b,w].
def subAtomD:DFormula:=.ex (.ex (.ex (.ex
  (dand (subTermAt (.var 9) (.var 3) (.var 2))
    (dand (subTermAt (.var 9) (.var 1) (.var 0))
      (dand (.eq (.var 5) (eqCodeT (.var 3) (.var 1)))
        (.eq (.var 4) (eqCodeT (.var 2) (.var 0)))))))))
def subAtomSigma:Sigma subAtomD:=sigma_ex (sigma_ex (sigma_ex (sigma_ex
  (sigma_and (subTermAtSigma _ _ _) (sigma_and (subTermAtSigma _ _ _)
    (sigma_and (sigma_of_bounded (.eq _ _)) (sigma_of_bounded (.eq _ _))))))))
def subFormLocalD:DFormula:=dor subAtomD (dor (subUnaryD negT) (subBinaryD impT))
def subFormLocalSigma:Sigma subFormLocalD:=sigma_or subAtomSigma (sigma_or (subUnarySigma _) (subBinarySigma _))
def subFormLocalAt (v u k a b w:PATerm):DFormula:=substF (subArgs6 v u k a b w) subFormLocalD
def subFormLocalAtSigma (v u k a b w:PATerm):Sigma (subFormLocalAt v u k a b w):=sigma_subst _ subFormLocalSigma
def subFormTraceD:DFormula:=dallBelow (.succ (.var 0)) (.ex (.ex
  (dand (subReadAt (.var 4) (.var 5) (.var 2) (.var 1) (.var 0))
    (subFormLocalAt (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6)))))
def subFormTraceSigma:Sigma subFormTraceD:=sigma_dall _
  (sigma_ex (sigma_ex (sigma_and (subReadSigma _ _ _ _ _) (subFormLocalAtSigma _ _ _ _ _ _))))
def subFormTraceAt (n a b w:PATerm):DFormula:=substF (eqArgs4 n a b w) subFormTraceD
def subFormTraceAtSigma (n a b w:PATerm):Sigma (subFormTraceAt n a b w):=sigma_subst _ subFormTraceSigma
def subFormD:DFormula:=.ex (.ex (.ex (dand (subFormTraceAt (.var 2) (.var 1) (.var 0) (.var 3))
    (subReadAt (.var 1) (.var 0) (.var 2) (.var 4) (.var 5)))))
def subFormSigma:Sigma subFormD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (subFormTraceAtSigma _ _ _ _) (subReadSigma _ _ _ _ _))))
def subFormAt (w u v:PATerm):DFormula:=substF (args3 w u v) subFormD
def subFormAtSigma (w u v:PATerm):Sigma (subFormAt w u v):=sigma_subst _ subFormSigma

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
def SubAtom (v u w:A.α):Prop:=∃s t r z,SubTermGuard A P w s t∧SubTermGuard A P w r z∧
  u=eqCodeM A s r∧v=eqCodeM A t z
def SubFormLocal (v u k a b w:A.α):Prop:=SubAtom A P v u w∨
  SubUnary A P (negM A) v u k a b∨SubBinary A P (impM A) v u k a b
def SubFormTrace (n a b w:A.α):Prop:=∀k,leP A k n→
  ∃u v,PairRead A P a b k u v∧SubFormLocal A P v u k a b w
def SubFormGuard (w u v:A.α):Prop:=∃n a b,SubFormTrace A P n a b w∧PairRead A P a b n u v

theorem subAtom_model (ρ:A.Env):feval A ρ subAtomD↔SubAtom A P (ρ 0) (ρ 1) (ρ 5):=by
  change (∃s t r z,feval A (push z (push r (push t (push s ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subTermAt_model A P]
  rfl

theorem subFormLocal_model (ρ:A.Env):feval A ρ subFormLocalD↔SubFormLocal A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5):=by
  unfold subFormLocalD SubFormLocal
  rw [Arithmetic.dor_eval,Arithmetic.dor_eval,subAtom_model A P,
    subUnary_model A P negT (negM A) (fun _ _=>rfl),
    subBinary_model A P impT (impM A) (fun _ _ _=>rfl)]

theorem subFormLocalAt_model (ρ:A.Env)(v u k a b w:PATerm):
    feval A ρ (subFormLocalAt v u k a b w)↔
      SubFormLocal A P (teval A ρ v) (teval A ρ u) (teval A ρ k) (teval A ρ a) (teval A ρ b) (teval A ρ w):=by
  rw [subFormLocalAt,Arithmetic.substF_eval,subFormLocal_model A P]
  rfl
theorem subFormTrace_model (ρ:A.Env):feval A ρ subFormTraceD↔SubFormTrace A P (ρ 0) (ρ 1) (ρ 2) (ρ 3):=by
  rw [subFormTraceD,pure_dall A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃u v,feval A (push v (push u (push k ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subRead_model A P,subFormLocalAt_model A P]
  change (∀k,ltP A k (A.succ (ρ 0))→∃u v,PairRead A P (ρ 1) (ρ 2) k u v∧SubFormLocal A P v u k (ρ 1) (ρ 2) (ρ 3))↔_
  simp only [SubFormTrace,lt_succ_le A C]
theorem subFormTraceAt_model (ρ:A.Env)(n a b w:PATerm):
    feval A ρ (subFormTraceAt n a b w)↔SubFormTrace A P (teval A ρ n) (teval A ρ a) (teval A ρ b) (teval A ρ w):=by
  rw [subFormTraceAt,Arithmetic.substF_eval,subFormTrace_model A P]
  rfl
theorem subForm_model (ρ:A.Env):feval A ρ subFormD↔SubFormGuard A P (ρ 0) (ρ 1) (ρ 2):=by
  change (∃n a b,feval A (push b (push a (push n ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,subFormTraceAt_model A P,subRead_model A P]
  rfl
theorem subFormAt_model (ρ:A.Env)(w u v:PATerm):feval A ρ (subFormAt w u v)↔
    SubFormGuard A P (teval A ρ w) (teval A ρ u) (teval A ρ v):=by
  rw [subFormAt,Arithmetic.substF_eval,subForm_model A P]
  rfl

#print axioms subAtom_model
#print axioms subFormLocal_model
#print axioms subFormTrace_model
#print axioms subFormSigma
#print axioms subFormAt_model
end ATG.PAResearch.L2741
