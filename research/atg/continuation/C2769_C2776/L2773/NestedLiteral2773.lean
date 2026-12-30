import NestedVariable2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def termFree (d:Nat):PATerm→List Nat
  | .var i=>if i<d then [] else [i-d]
  | .zero=>[]
  | .succ t=>termFree d t
  | .add s t=>termFree d s++termFree d t
  | .mul s t=>termFree d s++termFree d t
def formulaFree (d:Nat):DFormula→List Nat
  | .eq s t=>termFree d s++termFree d t
  | .neg p=>formulaFree d p
  | .imp p q=>formulaFree d p++formulaFree d q
  | .all p=>formulaFree (d+1) p
  | .ex p=>formulaFree (d+1) p
theorem formTerm_congr (A:Arithmetic)(σ τ:A.Env)(d:Nat)(t:PATerm)
    (h:∀i∈termFree d t,σ i=τ i):formTermM A σ d t=formTermM A τ d t:=by
  induction t with
  | var i=>
    by_cases hi:i<d
    · simp [formTermM,hi]
    · simp only [formTermM,if_neg hi]
      exact h _ (by simp [termFree,hi])
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) (ih h)
  | add s t ih jh=>
    exact congrArg₂ (addCodeM A) (ih (fun i hi=>h i (by simp [termFree,hi])))
      (jh (fun i hi=>h i (by simp [termFree,hi])))
  | mul s t ih jh=>
    exact congrArg₂ (mulCodeM A) (ih (fun i hi=>h i (by simp [termFree,hi])))
      (jh (fun i hi=>h i (by simp [termFree,hi])))
theorem form_congr (A:Arithmetic)(σ τ:A.Env)(d:Nat)(p:DFormula)
    (h:∀i∈formulaFree d p,σ i=τ i):formM A σ d p=formM A τ d p:=by
  induction p generalizing d with
  | eq s t=>
    exact congrArg₂ (eqCodeM A)
      (formTerm_congr A σ τ d s (fun i hi=>h i (by simp [formulaFree,hi])))
      (formTerm_congr A σ τ d t (fun i hi=>h i (by simp [formulaFree,hi])))
  | neg p ih=>exact congrArg (negM A) (ih d h)
  | imp p q ih jh=>
    exact congrArg₂ (impM A)
      (ih d (fun i hi=>h i (by simp [formulaFree,hi])))
      (jh d (fun i hi=>h i (by simp [formulaFree,hi])))
  | all p ih=>exact congrArg (allM A) (ih (d+1) h)
  | ex p ih=>exact congrArg (exCodeM A) (ih (d+1) h)

def numeralClosed (n:Nat):ClosedTerm (PATerm.numeral n):=by
  induction n with
  | zero=>exact .zero
  | succ n ih=>exact .succ ih
theorem std_numM (i:Nat):numM StandardNat i=i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>exact congrArg Nat.succ ih

theorem formTerm_standard (σ:Nat→Nat)(d:Nat)(t:PATerm):
    formTermM StandardNat (fun i=>gnumTerm (PATerm.numeral (σ i))) d t=
      gnumTerm (substT (underN (fun i=>PATerm.numeral (σ i)) d) t):=by
  induction t with
  | var i=>
    by_cases hi:i<d
    · simp only [formTermM,if_pos hi,substT,underN_below _ _ _ hi]
      change StandardNat.mul (numM StandardNat 5) (numM StandardNat i)=gnumTerm (.var i)
      rw [std_numM 5,std_numM i]
      rfl
    · have he:d+(i-d)=i:=by omega
      simp only [formTermM,if_neg hi,substT]
      have h:=underN_at (fun i=>PATerm.numeral (σ i)) d (i-d)
      rw [he,liftN_closed (numeralClosed (σ (i-d)))] at h
      rw [h]
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM StandardNat) ih
  | add s t ih jh=>
    exact congrArg₂ (addCodeM StandardNat) ih jh
  | mul s t ih jh=>
    exact congrArg₂ (mulCodeM StandardNat) ih jh
theorem form_standard (σ:Nat→Nat)(d:Nat)(p:DFormula):
    formM StandardNat (fun i=>gnumTerm (PATerm.numeral (σ i))) d p=
      gnumDF (substF (underN (fun i=>PATerm.numeral (σ i)) d) p):=by
  induction p generalizing d with
  | eq s t=>
    exact congrArg₂ (eqCodeM StandardNat) (formTerm_standard σ d s) (formTerm_standard σ d t)
  | neg p ih=>exact congrArg (negM StandardNat) (ih d)
  | imp p q ih jh=>
    exact congrArg₂ (impM StandardNat) (ih d) (jh d)
  | all p ih=>exact congrArg (allM StandardNat) (ih (d+1))
  | ex p ih=>exact congrArg (exCodeM StandardNat) (ih (d+1))

noncomputable def nestedTruthProofD (values codes:TS)(p:DFormula):DFormula:=
  let φ:=substF values p
  let c:=formT codes 0 p
  .imp (variableGuardD values codes (formulaFree 0 p))
    (dand (.imp φ (generalProvAt c)) (.imp (.neg φ) (generalProvAt (negT c))))

variable (A:Arithmetic.{0})(P:ModelsPA A)
include P in
theorem nested_truth_to_proof (ρ:A.Env)(values codes:TS){p:DFormula}(f:BVar p):
    feval A ρ (nestedTruthProofD values codes p):=by
  change feval A ρ (variableGuardD values codes (formulaFree 0 p))→feval A ρ (dand _ _)
  rw [variableGuard_model A P,Arithmetic.dand_eval]
  intro h
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (formulaFree 0 p) h
  have hc:=form_congr A σ τ 0 p hcon
  change (feval A ρ (substF values p)→feval A ρ (generalProvAt (formT codes 0 p)))∧
    (¬feval A ρ (substF values p)→feval A ρ (generalProvAt (negT (formT codes 0 p))))
  rw [Arithmetic.substF_eval,generalProvAt_model A P,generalProvAt_model A P,form_eval,negT_eval,form_eval]
  change (feval A env p→GeneralProvRel A P (formM A σ 0 p))∧
    (¬feval A env p→GeneralProvRel A P (negM A (formM A σ 0 p)))
  rw [hc]
  exact all_nested_proof A P f env τ hτ

#print axioms form_standard
#print axioms nested_truth_to_proof
end ATG.PAResearch.L2773
