import OrderLeaves2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)

theorem term_lift_one (A:Arithmetic)(σ:A.Env)(t:PATerm):
    formTermM A σ 1 (liftT t)=formTermM A σ 0 t:=by
  induction t with
  | var i=>simp [liftT,formTermM]
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) ih
  | add s t ih jh=>exact congrArg₂ (addCodeM A) ih jh
  | mul s t ih jh=>exact congrArg₂ (mulCodeM A) ih jh

theorem form_lt (A:Arithmetic.{0})(P:ModelsPA A)(σ:A.Env)(s t:PATerm):
    formM A σ 0 (dlt s t)=ltClosedM A (formTermM A σ 0 s) (formTermM A σ 0 t):=by
  simp [dlt,formM,formTermM,ltClosedM,term_lift_one]
  rw [show varCodeM A (numM A 0)=A.zero from (core_of_literal_PA A P).mul0 _]

theorem form_le (A:Arithmetic.{0})(P:ModelsPA A)(σ:A.Env)(s t:PATerm):
    formM A σ 0 (dle s t)=leClosedM A (formTermM A σ 0 s) (formTermM A σ 0 t):=by
  simp [dle,formM,formTermM,leClosedM,term_lift_one]
  rw [show varCodeM A (numM A 0)=A.zero from (core_of_literal_PA A P).mul0 _]

theorem ltGuard (A:Arithmetic.{0})(P:ModelsPA A){s t:A.α}(hs:TermGuard A P s)(ht:TermGuard A P t):
    AnyFormGuard A P (negM A (ltClosedM A s t)):=by
  let σ:A.Env:=push s (push t (fun _=>zeroCodeM A))
  have hg:∀i,TermGuard A P (σ i):=by
    intro i;cases i with
    | zero=>exact hs
    | succ i=>cases i with
      | zero=>exact ht
      | succ i=>exact guard_zero A P
  have he:=formGuard A P σ hg (.neg (dlt (.var 0) (.var 1)))
  change AnyFormGuard A P (negM A (formM A σ 0 (dlt (.var 0) (.var 1)))) at he
  rw [form_lt A P] at he
  exact he

theorem eqGuard (A:Arithmetic.{0})(P:ModelsPA A){s t:A.α}(hs:TermGuard A P s)(ht:TermGuard A P t):
    AnyFormGuard A P (eqCodeM A s t):=by
  let σ:A.Env:=push s (push t (fun _=>zeroCodeM A))
  have hg:∀i,TermGuard A P (σ i):=by
    intro i;cases i with
    | zero=>exact hs
    | succ i=>cases i with
      | zero=>exact ht
      | succ i=>exact guard_zero A P
  exact formGuard A P σ hg (.eq (.var 0) (.var 1))

#print axioms term_lift_one
#print axioms form_lt
#print axioms form_le
#print axioms ltGuard
#print axioms eqGuard
end ATG.PAResearch.L2781
