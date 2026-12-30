import LiteralCalls2557
namespace ATG.PAResearch.L2557
open PNP.Meta.PA ATG.PAResearch.L2517
open Arithmetic (feval push teval)
variable (A:Arithmetic)

def compAux {m n:Nat} (f:LiteralFn A n) (g:Fin n→LiteralFn A m) :
    (k:Nat)→k≤n→PATerm→(Fin m→PATerm)→(Fin n→PATerm)→DFormula
  | 0,_,y,_,v=>call A f y v
  | k+1,h,y,x,v=>.ex (dand
      (call A (g ⟨k,by omega⟩) (.var 0) (fun i=>liftT (x i)))
      (compAux f g k (by omega) (liftT y) (fun i=>liftT (x i))
        (fun i=>if i.val=k then .var 0 else liftT (v i))))

theorem compAux_eval {m n:Nat} (f:LiteralFn A n) (g:Fin n→LiteralFn A m) (k:Nat) (h:k≤n)
    (ρ:A.Env) (y:PATerm) (x:Fin m→PATerm) (v:Fin n→PATerm) :
    feval A ρ (compAux A f g k h y x v) ↔
      teval A ρ y=f.run (fun i=>if i.val<k then (g i).run (fun j=>teval A ρ (x j)) else teval A ρ (v i)) := by
  induction k generalizing ρ y x v with
  | zero =>
    simp [compAux,call_eval]
  | succ k ih =>
    rw [compAux]
    change (∃z,feval A (push z ρ) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,call_eval,ih,Arithmetic.liftT_eval]
    constructor
    · rintro ⟨z,hz,hy⟩
      change z=(g ⟨k,by omega⟩).run (fun i=>teval A ρ (x i)) at hz
      rw [hy]
      congr 1
      funext i
      by_cases hi:i.val<k
      · simp [hi,show i.val<k+1 by omega]
      · by_cases hi':i.val=k
        · have he:i=⟨k,by omega⟩:=Fin.ext hi'
          simp [hi,hi',show i.val<k+1 by omega,Arithmetic.teval,Arithmetic.push,hz,he]
        · simp [hi,hi',show ¬i.val<k+1 by omega,Arithmetic.liftT_eval]
    · intro hy
      refine ⟨(g ⟨k,by omega⟩).run (fun i=>teval A ρ (x i)),rfl,?_⟩
      rw [hy]
      congr 1
      funext i
      by_cases hi:i.val<k
      · simp [hi,show i.val<k+1 by omega]
      · by_cases hi':i.val=k
        · have he:i=⟨k,by omega⟩:=Fin.ext hi'
          simp [hi,hi',show i.val<k+1 by omega,Arithmetic.teval,Arithmetic.push,he]
        · simp [hi,hi',show ¬i.val<k+1 by omega,Arithmetic.liftT_eval]

def composeFn {m n:Nat} (f:LiteralFn A n) (g:Fin n→LiteralFn A m) : LiteralFn A m where
  body:=compAux A f g n (Nat.le_refl _) (.var 0) (fun i=>.var (i.val+1)) (fun _=>.zero)
  run:=fun x=>f.run (fun i=>(g i).run x)
  exact:=by
    intro ρ
    rw [compAux_eval A]
    simp only [Fin.isLt,if_true,Arithmetic.teval]

def variableFn {n:Nat}(i:Fin n):LiteralFn A n where
  body:=.eq (.var 0) (.var (i.val+1))
  run:=fun x=>x i
  exact:=fun _=>Iff.rfl

#print axioms compAux_eval
#print axioms composeFn
end ATG.PAResearch.L2557
