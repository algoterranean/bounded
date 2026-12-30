import NativeExec2605
namespace ATG.PAResearch.L2605
open ATG.TwoSorted Primrec
set_option maxHeartbeats 800000
abbrev EnvRep:=List Nat×Nat
abbrev EnvPairD:=EnvRep×EnvRep
def listEnvD (l:EnvRep) (i:Nat):Nat := (l.1[i]?).getD l.2

theorem listEnvD_PR (i:Nat):Primrec (fun l:EnvRep=>listEnvD l i) :=
  option_getD.comp (list_getElem?.comp fst (const i)) snd

theorem listEnvD_cons (x:Nat) (l:EnvRep):listEnvD (x::l.1,l.2)=push x (listEnvD l):=by
  funext i;cases i <;> rfl

theorem numEvalD_PR (t:NTerm):Primrec (fun a:EnvPairD=>numEval (listEnvD a.1) (listEnvD a.2) t):=by
  induction t with
  | var i=>exact (listEnvD_PR i).comp fst
  | zero=>exact const 0
  | one=>exact const 1
  | add a b ha hb=>exact nat_add.comp ha hb
  | mul a b ha hb=>exact nat_mul.comp ha hb
  | length i=>exact length_PR.comp ((listEnvD_PR i).comp snd)

theorem extendedD_PR : Primrec (fun a:EnvPairD×Nat=>(((a.2::a.1.1.1,a.1.1.2),a.1.2) : EnvPairD)) :=
  Primrec.pair (Primrec.pair (list_cons.comp snd (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))) (snd.comp fst)

theorem formEvalD_PR (p:Formula):Primrec (fun a:EnvPairD=>formEval (listEnvD a.1) (listEnvD a.2) p):=by
  induction p with
  | falsum=>exact const false
  | truth=>exact const true
  | eq a b=>exact (Primrec.eq.comp (numEvalD_PR a) (numEvalD_PR b)).decide
  | strEq i j=>exact (Primrec.eq.comp ((listEnvD_PR i).comp snd) ((listEnvD_PR j).comp snd)).decide
  | le a b=>exact (nat_le.comp (numEvalD_PR a) (numEvalD_PR b)).decide
  | bit a j=>exact bit_PR.comp ((listEnvD_PR j).comp snd) (numEvalD_PR a)
  | not p ih=>exact Primrec.not.comp ih
  | and p q ih jh=>exact Primrec.and.comp ih jh
  | or p q ih jh=>exact Primrec.or.comp ih jh
  | implies p q ih jh=>exact Primrec.or.comp (Primrec.not.comp ih) jh
  | allLE t p ih=>
    exact (bounded_all_PR (Primrec.succ.comp (numEvalD_PR t)) (ih.comp extendedD_PR)).of_eq
      (fun a=>by simp [formEval,listEnvD_cons])
  | someLE t p ih=>
    exact (bounded_any_PR (Primrec.succ.comp (numEvalD_PR t)) (ih.comp extendedD_PR)).of_eq
      (fun a=>by simp [formEval,listEnvD_cons])

#print axioms listEnvD_PR
#print axioms numEvalD_PR
#print axioms formEvalD_PR
end ATG.PAResearch.L2605
