import LocalBody2693
import NaturalProofPR2685
namespace ATG.PAResearch.L2693
open PNP.Meta.PA Primrec ATG.PAResearch.L2669 ATG.PAResearch.L2525
open ATG.PAResearch.L2677
open ATG.PAResearch.L2685
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def arity : Nat→Nat
  | 0=>1 | 1=>2 | 2=>3 | 3=>1 | 4=>1 | 5=>1 | 6=>2 | 7=>1 | 8=>3
  | 9=>1 | 10=>1 | 11=>1 | 12=>2 | 13=>2 | 14=>2 | 15=>2 | 16=>1 | 17=>1 | _=>0

def rule (k:Nat) (p:Frame):Option DFormula:=
  if p.2.length=arity k then body k p else none

theorem rule_PR (k:Nat) (hk:k<18):Primrec (rule k):=
  Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const (arity k))) (body_PR k hk) (const none)

def roster (p:Frame):List (Option DFormula):=List.ofFn (fun i:Fin 18=>rule i.val p)
theorem roster_PR:Primrec roster:=list_ofFn (fun i=>rule_PR i.val i.isLt)

def dispatch (prev:List DFormula) (l:Line):Option DFormula:=
  (roster (prev,l.2))[l.1]?.getD none
theorem dispatch_PR:Primrec₂ dispatch:=
  (option_getD.comp (list_getElem?.comp (roster_PR.comp (Primrec.pair fst (snd.comp snd))) (fst.comp snd))
    (const none)).to₂

theorem dispatch_eval (prev:List DFormula) (k:Nat) (xs:List Nat):
    dispatch prev (k,xs)=if k<18 then rule k (prev,xs) else none:=by
  unfold dispatch roster
  rw [List.getElem?_ofFn]
  split <;> rfl

theorem mapO_do {a b:Type} (f:a→b) (x:Option a):
    x.map f=x.bind (fun u=>some (f u)):=by cases x <;> rfl

theorem map2O_do {a b c:Type} (f:a→b→c) (x:Option a) (y:Option b):
    map2O f x y=(do let u ← x;let v ← y;pure (f u v)) :=by
  cases x <;> cases y <;> rfl

theorem map3O_do {a b c d:Type} (f:a×b×c→d) (x:Option a) (y:Option b) (z:Option c):
    map3O f x y z=(do let u ← x;let v ← y;let w ← z;pure (f (u,v,w))) :=by
  cases x <;> cases y <;> cases z <;> rfl

theorem contra_body (prev:List DFormula) (a:Nat):
    body 5 (prev,[a])=checkLine prev (5,[a]):=by
  simp only [body,impArg,pArg,arg,Prod.fst,Prod.snd,List.getElem?_cons_zero,Option.getD_some]
  change ((prev[a]?).bind impParts).map contraS=_
  rw [checkLine]
  cases prev[a]? with
  | none=>rfl
  | some f=>cases f <;> simp [impParts_exact,contraS]

theorem mp_body (prev:List DFormula) (a b:Nat):
    body 6 (prev,[a,b])=checkLine prev (6,[a,b]):=by
  simp only [body,impArg,pArg,arg,Prod.fst,Prod.snd,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  change bind2O mpS ((prev[a]?).bind impParts) (prev[b]?)=_
  rw [checkLine]
  cases prev[a]? with
  | none=>rfl
  | some f=>
    cases f <;> simp [impParts_exact,bind2O,mpS]
    rename_i f g
    cases prev[b]? <;> simp [mpS]

-- Complete exact correspondence for all 18 tags, all malformed arities,
-- all malformed operand codes and all out-of-range indices.
theorem rule_exact_lt (prev:List DFormula) (k:Nat) (xs:List Nat) (hk:k<18):
    rule k (prev,xs)=checkLine prev (k,xs):=by
  interval_cases k <;>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;>
    simp [rule,arity,body,checkLine,fArg,tArg,pArg,arg,identS,kS,sS,dnS,dniS,reflS,
      eqSubS,allElimS,allDistS,allShiftS,exIntroS,exDualS,exDualRevS,
      mapO_do,map2O_do,map3O_do,contra_body,mp_body]
  all_goals try rfl
  all_goals try (rw [← mapO_do]; exact contra_body prev a)
  all_goals try (exact mp_body prev a b)
  all_goals try (split <;> rfl)

theorem checkLine_outside (prev:List DFormula) (k:Nat) (xs:List Nat) (hk:18≤k):
    checkLine prev (k,xs)=none:=by
  obtain ⟨j,rfl⟩:∃j,k=j+18:=⟨k-18,by omega⟩
  rfl

theorem dispatch_exact (prev:List DFormula) (l:Line):dispatch prev l=checkLine prev l:=by
  obtain ⟨k,xs⟩:=l
  rw [dispatch_eval]
  split
  · rename_i h;exact rule_exact_lt prev k xs h
  · rename_i h;exact (checkLine_outside prev k xs (by omega)).symm

theorem checkLine_PR:Primrec₂ checkLine:=dispatch_PR.of_eq dispatch_exact
theorem codeStep_PR:Primrec₂ codeStep:=codeStep_PR_of_line checkLine_PR
theorem numericProof_PR:Primrec₂ numericProof:=numericProof_PR_of_line checkLine_PR

#print axioms dispatch_PR
#print axioms rule_exact_lt
#print axioms checkLine_outside
#print axioms dispatch_exact
#print axioms checkLine_PR
#print axioms codeStep_PR
#print axioms numericProof_PR
end ATG.PAResearch.L2693
