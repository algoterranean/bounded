import NativeExec2605
namespace ATG.PAResearch.L2605
open ATG.TwoSorted Primrec
set_option maxHeartbeats 800000
abbrev EnvPair:=List Nat×List Nat
def listEnv (l:List Nat) (i:Nat):Nat := (l[i]?).getD 0

theorem listEnv_PR (i:Nat):Primrec (fun l:List Nat=>listEnv l i) :=
  option_getD.comp (list_getElem?.comp Primrec.id (const i)) (const 0)

theorem listEnv_cons (x:Nat) (l:List Nat):listEnv (x::l)=push x (listEnv l):=by
  funext i;cases i <;> rfl

theorem numEval_PR (t:NTerm):Primrec (fun a:EnvPair=>numEval (listEnv a.1) (listEnv a.2) t):=by
  induction t with
  | var i=>exact (listEnv_PR i).comp fst
  | zero=>exact const 0
  | one=>exact const 1
  | add a b ha hb=>exact nat_add.comp ha hb
  | mul a b ha hb=>exact nat_mul.comp ha hb
  | length i=>exact length_PR.comp ((listEnv_PR i).comp snd)

theorem extended_PR : Primrec (fun a:EnvPair×Nat=>((a.2::a.1.1,a.1.2) : EnvPair)) :=
  Primrec.pair (list_cons.comp snd (fst.comp fst)) (snd.comp fst)

theorem formEval_PR (p:Formula):Primrec (fun a:EnvPair=>formEval (listEnv a.1) (listEnv a.2) p):=by
  induction p with
  | falsum=>exact const false
  | truth=>exact const true
  | eq a b=>exact (Primrec.eq.comp (numEval_PR a) (numEval_PR b)).decide
  | strEq i j=>exact (Primrec.eq.comp ((listEnv_PR i).comp snd) ((listEnv_PR j).comp snd)).decide
  | le a b=>exact (nat_le.comp (numEval_PR a) (numEval_PR b)).decide
  | bit a j=>exact bit_PR.comp ((listEnv_PR j).comp snd) (numEval_PR a)
  | not p ih=>exact Primrec.not.comp ih
  | and p q ih jh=>exact Primrec.and.comp ih jh
  | or p q ih jh=>exact Primrec.or.comp ih jh
  | implies p q ih jh=>exact Primrec.or.comp (Primrec.not.comp ih) jh
  | allLE t p ih=>
    exact (bounded_all_PR (Primrec.succ.comp (numEval_PR t)) (ih.comp extended_PR)).of_eq
      (fun a=>by simp [formEval,listEnv_cons])
  | someLE t p ih=>
    exact (bounded_any_PR (Primrec.succ.comp (numEval_PR t)) (ih.comp extended_PR)).of_eq
      (fun a=>by simp [formEval,listEnv_cons])

#print axioms listEnv_PR
#print axioms numEval_PR
#print axioms formEval_PR
end ATG.PAResearch.L2605
