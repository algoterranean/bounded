import GeneralEqualitySub2773
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2677 ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

theorem raise_underN (d i:Nat):
    underN (fun i=>PATerm.var (i+1)) d i = .var (if i<d then i else i+1):=by
  induction d generalizing i with
  | zero=>simp [underN]
  | succ d ih=>
    cases i with
    | zero=>simp [underN,under]
    | succ i=>
      change liftT (underN (fun i=>PATerm.var (i+1)) d i)=_
      rw [ih]
      by_cases h:i<d
      · simp [h,show i+1<d+1 by omega,liftT]
      · simp [h,show ¬i+1<d+1 by omega,liftT]

theorem formTerm_raise (A:Arithmetic)(σ:A.Env)(s:A.α)(d:Nat)(t:PATerm):
    formTermM A (push s σ) d (substT (underN (fun i=>.var (i+1)) d) t)=formTermM A σ d t:=by
  induction t with
  | var i=>
    rw [substT,raise_underN]
    by_cases hi:i<d
    · simp [if_pos hi,formTermM,hi]
    · rw [if_neg hi]
      have h':¬i+1<d:=by omega
      simp only [formTermM,if_neg hi,if_neg h']
      have he:i+1-d=(i-d)+1:=by omega
      rw [he];rfl
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) ih
  | add s t ih jh=>exact congrArg₂ (addCodeM A) ih jh
  | mul s t ih jh=>exact congrArg₂ (mulCodeM A) ih jh

theorem form_raise (A:Arithmetic)(σ:A.Env)(s:A.α)(d:Nat)(p:DFormula):
    formM A (push s σ) d (substF (underN (fun i=>.var (i+1)) d) p)=formM A σ d p:=by
  induction p generalizing d with
  | eq a b=>exact congrArg₂ (eqCodeM A) (formTerm_raise A σ s d a) (formTerm_raise A σ s d b)
  | neg p ih=>exact congrArg (negM A) (ih d)
  | imp p q ih jh=>exact congrArg₂ (impM A) (ih d) (jh d)
  | all p ih=>exact congrArg (allM A) (ih (d+1))
  | ex p ih=>exact congrArg (exCodeM A) (ih (d+1))

theorem term_liftN_zero (A:Arithmetic)(σ:A.Env)(t:PATerm):
    formTermM A σ 2 (liftT (liftT t))=formTermM A σ 0 t:=by
  induction t with
  | var i=>simp [liftT,formTermM,Nat.add_assoc]
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) ih
  | add s t ih jh=>exact congrArg₂ (addCodeM A) ih jh
  | mul s t ih jh=>exact congrArg₂ (mulCodeM A) ih jh

theorem form_dexTerm (A:Arithmetic.{0})(P:ModelsPA A)(σ:A.Env)(t:PATerm)(p:DFormula):
    formM A σ 0 (dexBelow t p)=boundedExM A (formTermM A σ 0 t) (formM A σ 1 p):=by
  simp [dexBelow,dlt,dand,liftT,formM,formTermM,boundedExM,ltBodyM,Nat.add_assoc]
  rw [show varCodeM A (numM A 1)=numM A 5 from mul_one A (core_of_literal_PA A P) _,
      show varCodeM A (numM A 0)=A.zero from (core_of_literal_PA A P).mul0 _]
  rw [show formTermM A σ 2 (liftT (liftT t))=formTermM A σ 0 t from term_liftN_zero A σ t]

theorem form_dallTerm (A:Arithmetic.{0})(P:ModelsPA A)(σ:A.Env)(t:PATerm)(p:DFormula):
    formM A σ 0 (dallBelow t p)=boundedAllM A (formTermM A σ 0 t) (formM A σ 1 p):=by
  unfold dallBelow
  change negM A (formM A σ 0 (dexBelow t (.neg p)))=_
  rw [form_dexTerm A P]
  rfl

theorem form_shifted (A:Arithmetic)(σ:A.Env)(s:A.α)(p:DFormula):
    formM A (push s σ) 1 (shiftedBody p)=formM A σ 1 p:=form_raise A σ s 1 p

#print axioms raise_underN
#print axioms form_raise
#print axioms term_liftN_zero
#print axioms form_dexTerm
#print axioms form_dallTerm
#print axioms form_shifted
end ATG.PAResearch.L2781
