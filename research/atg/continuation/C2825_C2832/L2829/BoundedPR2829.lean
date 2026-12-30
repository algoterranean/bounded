import NativeOmega2821
import TotalPR2701
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2701
open Primrec
set_option maxHeartbeats 2000000

theorem term_eval_PR2829 {α:Type} [Primcodable α] (ρ:α→Nat→Nat)
    (hρ:∀i,Primrec (fun a=>ρ a i))(t:PATerm):Primrec (fun a=>t.evalE (ρ a)):=by
  induction t with
  | var i=>exact hρ i
  | zero=>exact Primrec.const 0
  | succ t ih=>exact Primrec.succ.comp ih
  | add s t ih jh=>exact nat_add.comp ih jh
  | mul s t ih jh=>exact nat_mul.comp ih jh

theorem push_eval_PR2829 {α:Type} [Primcodable α](ρ:α→Nat→Nat)
    (hρ:∀i,Primrec (fun a=>ρ a i)):
    ∀i,Primrec (fun p:Nat×α=>pushE p.1 (ρ p.2) i):=by
  intro i
  cases i with
  | zero=>exact fst
  | succ i=>exact (hρ i).comp snd

-- Uniform in the primitive-recursively coded parameter type. The
-- syntax is fixed (not a universal evaluator across all bounded syntax).
theorem literal_eval_PR2829 {f:DFormula}(hf:LiteralBounded f):
    ∀{α:Type} [Primcodable α] (ρ:α→Nat→Nat)(hρ:∀i,Primrec (fun a=>ρ a i)),
      PrimrecPred (fun a=>f.evalE (ρ a)):=by
  induction hf with
  | eq s t=>
    intro α _ ρ hρ
    exact Primrec.eq.comp (term_eval_PR2829 ρ hρ s) (term_eval_PR2829 ρ hρ t)
  | lt s t=>
    intro α _ ρ hρ
    exact (nat_lt.comp (term_eval_PR2829 ρ hρ s) (term_eval_PR2829 ρ hρ t)).of_eq (fun a=>(dlt_evalE s t (ρ a)).symm)
  | le s t=>
    intro α _ ρ hρ
    exact (nat_le.comp (term_eval_PR2829 ρ hρ s) (term_eval_PR2829 ρ hρ t)).of_eq (fun a=>(dle_evalE s t (ρ a)).symm)
  | neg h ih=>
    intro α _ ρ hρ
    exact (ih ρ hρ).not
  | imp h k ih jh=>
    intro α _ ρ hρ
    apply (((ih ρ hρ).not).or (jh ρ hρ)).of_eq
    intro a
    classical
    change (¬_ ∨ _)↔(_→_)
    tauto
  | and h k ih jh=>
    intro α _ ρ hρ
    exact ((ih ρ hρ).and (jh ρ hρ)).of_eq (fun a=>(dand_evalE _ _ (ρ a)).symm)
  | or h k ih jh=>
    intro α _ ρ hρ
    exact ((ih ρ hρ).or (jh ρ hρ)).of_eq (fun a=>(dor_evalE _ _ (ρ a)).symm)
  | @all t p hp ih=>
    intro α _ ρ hρ
    have hr:PrimrecRel (fun (x:Nat)(a:α)=>p.evalE (pushE x (ρ a))):=
      ih (fun q:Nat×α=>pushE q.1 (ρ q.2)) (push_eval_PR2829 ρ hρ)
    have hq := (hr.forall_mem_list.comp (list_range.comp (term_eval_PR2829 ρ hρ t)) Primrec.id)
    exact hq.of_eq (by intro a; rw [dallBelow_evalE]; simp)
  | @ex t p hp ih=>
    intro α _ ρ hρ
    have hr:PrimrecRel (fun (x:Nat)(a:α)=>p.evalE (pushE x (ρ a))):=
      ih (fun q:Nat×α=>pushE q.1 (ρ q.2)) (push_eval_PR2829 ρ hρ)
    have hq := (hr.exists_mem_list.comp (list_range.comp (term_eval_PR2829 ρ hρ t)) Primrec.id)
    exact hq.of_eq (by intro a; rw [dexBelow_evalE]; simp)

theorem bounded_eval_PR2829 {f:DFormula}(hf:Bounded f){α:Type}[Primcodable α]
    (ρ:α→Nat→Nat)(hρ:∀i,Primrec (fun a=>ρ a i)):
    PrimrecPred (fun a=>f.evalE (ρ a)):=
  literal_eval_PR2829 (normalizeBounded hf) ρ hρ

#print axioms term_eval_PR2829
#print axioms push_eval_PR2829
#print axioms literal_eval_PR2829
#print axioms bounded_eval_PR2829
end ATG.PAResearch.L2781
