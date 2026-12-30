import DepthFormulaClosure2765
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2669 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Actual historical code formation for arbitrary finite syntax. Preserve
-- de Bruijn bound slots i<d; substitute free slots with internal closed
-- term codes. Pure arithmetic polynomial code expressions.
def formTermM (A:Arithmetic)(σ:A.Env)(d:Nat):PATerm→A.α
  | .var i=>if i<d then varCodeM A (numM A i) else σ (i-d)
  | .zero=>zeroCodeM A
  | .succ t=>succCodeM A (formTermM A σ d t)
  | .add s t=>addCodeM A (formTermM A σ d s) (formTermM A σ d t)
  | .mul s t=>mulCodeM A (formTermM A σ d s) (formTermM A σ d t)
def formM (A:Arithmetic)(σ:A.Env)(d:Nat):DFormula→A.α
  | .eq s t=>eqCodeM A (formTermM A σ d s) (formTermM A σ d t)
  | .neg p=>negM A (formM A σ d p)
  | .imp p q=>impM A (formM A σ d p) (formM A σ d q)
  | .all p=>allM A (formM A σ (d+1) p)
  | .ex p=>exCodeM A (formM A σ (d+1) p)
def formTermT (σ:TS)(d:Nat):PATerm→PATerm
  | .var i=>if i<d then varCodeT (PATerm.numeral i) else σ (i-d)
  | .zero=>zeroCodeT
  | .succ t=>succCodeT (formTermT σ d t)
  | .add s t=>addCodeT (formTermT σ d s) (formTermT σ d t)
  | .mul s t=>mulCodeT (formTermT σ d s) (formTermT σ d t)
def formT (σ:TS)(d:Nat):DFormula→PATerm
  | .eq s t=>eqCodeT (formTermT σ d s) (formTermT σ d t)
  | .neg p=>negT (formT σ d p)
  | .imp p q=>impT (formT σ d p) (formT σ d q)
  | .all p=>allT (formT σ (d+1) p)
  | .ex p=>exCodeT (formT σ (d+1) p)

theorem formTerm_eval (A:Arithmetic)(ρ:A.Env)(σ:TS)(d:Nat)(t:PATerm):
    teval A ρ (formTermT σ d t)=formTermM A (Arithmetic.envT A ρ σ) d t:=by
  induction t with
  | var i=>
    simp only [formTermT,formTermM]
    split
    · change A.mul (numM A 5) (teval A ρ (PATerm.numeral i))=_
      rw [numeralM_eval];rfl
    · rfl
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) ih
  | add s t ih jh=>exact congrArg₂ (addCodeM A) ih jh
  | mul s t ih jh=>exact congrArg₂ (mulCodeM A) ih jh

theorem form_eval (A:Arithmetic)(ρ:A.Env)(σ:TS)(d:Nat)(p:DFormula):
    teval A ρ (formT σ d p)=formM A (Arithmetic.envT A ρ σ) d p:=by
  induction p generalizing d with
  | eq s t=>exact congrArg₂ (eqCodeM A) (formTerm_eval A ρ σ d s) (formTerm_eval A ρ σ d t)
  | neg p ih=>exact congrArg (negM A) (ih d)
  | imp p q ih jh=>exact congrArg₂ (impM A) (ih d) (jh d)
  | all p ih=>exact congrArg (allM A) (ih (d+1))
  | ex p ih=>exact congrArg (exCodeM A) (ih (d+1))

variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem num_lt (i d:Nat)(h:i<d):ltP A (numM A i) (numM A d):=by
  rw [numM_embed,numM_embed]
  exact (L2653.embed_lt A P _ _).mpr h

-- Actual arbitrary-carrier paired substitution for preserved slots:
-- at depth d, replace the newly freed variable by a closed witness.
theorem formTerm_sub (σ:A.Env)(hs:∀i,TermGuard A P (σ i))(d:Nat)(w:A.α)(t:PATerm):
    DepthTermGuard A P (numM A d) w (formTermM A σ (d+1) t) (formTermM A (push w σ) d t):=by
  induction t with
  | var i=>
    by_cases hi:i<d
    · simp only [formTermM,if_pos hi,if_pos (show i<d+1 by omega)]
      exact depthTerm_lower A P _ w _ (num_lt A P i d hi)
    · by_cases he:i=d
      · subst i
        simp only [formTermM,if_pos (Nat.lt_succ_self _),Nat.lt_irrefl,ite_false,Nat.sub_self]
        exact depthTerm_selected A P _ w
      · have hj:d+1≤i:=by omega
        simp only [formTermM,if_neg hi,if_neg (show ¬i<d+1 by omega)]
        have eq:i-d=(i-(d+1))+1:=by omega
        rw [eq]
        exact depthTerm_const A P _ w _ (hs _)
  | zero=>exact depthTerm_const A P _ w _ (guard_zero A P)
  | succ t ih=>exact depthTerm_succ A P ih
  | add s t ih jh=>exact depthTerm_add A P ih jh
  | mul s t ih jh=>exact depthTerm_mul A P ih jh

theorem form_sub (σ:A.Env)(hs:∀i,TermGuard A P (σ i))(d:Nat)(w:A.α)(p:DFormula):
    DepthFormGuard A P (numM A d) w (formM A σ (d+1) p) (formM A (push w σ) d p):=by
  induction p generalizing d with
  | eq s t=>exact depthForm_atom A P (formTerm_sub A P σ hs d w s) (formTerm_sub A P σ hs d w t)
  | neg p ih=>exact depthForm_neg A P (ih d)
  | imp p q ih jh=>exact depthForm_imp A P (ih d) (jh d)
  | all p ih=>exact depthForm_all A P (ih (d+1))
  | ex p ih=>exact depthForm_ex A P (ih (d+1))

theorem formTerm_same (σ:A.Env)(hs:∀i,TermGuard A P (σ i))(d:Nat)(w:A.α)(t:PATerm):
    DepthTermGuard A P (numM A d) w (formTermM A σ d t) (formTermM A σ d t):=by
  induction t with
  | var i=>
    by_cases h:i<d
    · simp only [formTermM,if_pos h]
      exact depthTerm_lower A P _ w _ (num_lt A P i d h)
    · simp only [formTermM,if_neg h]
      exact depthTerm_const A P _ w _ (hs _)
  | zero=>exact depthTerm_const A P _ w _ (guard_zero A P)
  | succ t ih=>exact depthTerm_succ A P ih
  | add s t ih jh=>exact depthTerm_add A P ih jh
  | mul s t ih jh=>exact depthTerm_mul A P ih jh

theorem form_same (σ:A.Env)(hs:∀i,TermGuard A P (σ i))(d:Nat)(w:A.α)(p:DFormula):
    DepthFormGuard A P (numM A d) w (formM A σ d p) (formM A σ d p):=by
  induction p generalizing d with
  | eq s t=>exact depthForm_atom A P (formTerm_same A P σ hs d w s) (formTerm_same A P σ hs d w t)
  | neg p ih=>exact depthForm_neg A P (ih d)
  | imp p q ih jh=>exact depthForm_imp A P (ih d) (jh d)
  | all p ih=>exact depthForm_all A P (ih (d+1))
  | ex p ih=>exact depthForm_ex A P (ih (d+1))

#print axioms form_eval
#print axioms formTerm_sub
#print axioms form_sub
#print axioms form_same
end ATG.PAResearch.L2773
