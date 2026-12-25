import BinaryPVCut

/-! Intrinsic one-sorted PV function formation from Jeřábek's numeric
PV presentation, Definition 2.2. No arbitrary-operation constructor.
Notation recursion permits guarded equations, with an explicit zero
completion on overflow; the unconditional bound is always retained.
The recursive arguments are (y,x...) and step (z,y,x...), i.e. a fixed
renumbering of the textbook's last two arguments. -/
namespace ATG.BinaryPVFormation
open ATG.BinaryPVCut ATG.NonstandardArithmetic
noncomputable section
set_option maxHeartbeats 1000000

abbrev Args (n:Nat):=Fin n→Nat
def push {n:Nat}(v:Nat)(x:Args n):Args (n+1):=Fin.cases v x
def tail {n:Nat}(x:Args (n+1)):Args n:=fun j=>x j.succ

def capValue (a b:Nat):Nat:=if a≤b then a else 0
theorem capValue_le (a b:Nat):capValue a b≤b:=by unfold capValue;split <;> omega
theorem capValue_eq {a b:Nat}(h:a≤b):capValue a b=a:=by simp [capValue,h]

def recValue {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)
    (x:Args n)(y:Nat):Nat:=
  if hy:y=0 then capValue (g x) (b (push 0 x))
  else
    let u:=y/2
    let z:=recValue g h0 h1 b x u
    capValue ((if y%2=0 then h0 else h1) (push z (push u x))) (b (push y x))
termination_by y
decreasing_by omega

theorem recValue_bound {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)
    (x:Args n)(y:Nat):recValue g h0 h1 b x y≤b (push y x):=by
  rw [recValue]
  split
  · rename_i h;subst y;exact capValue_le _ _
  · exact capValue_le _ _

theorem recValue_zero {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)
    (x:Args n)(h:g x≤b (push 0 x)):recValue g h0 h1 b x 0=g x:=by
  rw [recValue, dif_pos rfl,capValue_eq h]

theorem recValue_even {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)
    (x:Args n)(y:Nat)(hy:y≠0)
    (h:h0 (push (recValue g h0 h1 b x y) (push y x))≤b (push (2*y) x)):
    recValue g h0 h1 b x (2*y)=h0 (push (recValue g h0 h1 b x y) (push y x)):=by
  rw [recValue,dif_neg (by omega)]
  simp only [show (2*y)/2=y by omega,show (2*y)%2=0 by omega,if_true]
  exact capValue_eq h

theorem recValue_odd {n:Nat}(g:Args n→Nat)(h0 h1:Args (n+2)→Nat)(b:Args (n+1)→Nat)
    (x:Args n)(y:Nat)
    (h:h1 (push (recValue g h0 h1 b x y) (push y x))≤b (push (2*y+1) x)):
    recValue g h0 h1 b x (2*y+1)=h1 (push (recValue g h0 h1 b x y) (push y x)):=by
  rw [recValue,dif_neg (by omega)]
  simp only [show (2*y+1)/2=y by omega,show (2*y+1)%2≠0 by omega,if_false]
  exact capValue_eq h

mutual
inductive Code : Nat→Type where
  | zero : Code 0
  | succ : Code 1
  | add : Code 2
  | mul : Code 2
  | len : Code 1
  | msp : Code 2
  | smash : Code 2
  | compose {n:Nat}:Term n→Code n
  | notation {n:Nat}:Code n→Code (n+2)→Code (n+2)→Code (n+1)→Code (n+1)
inductive Term : Nat→Type where
  | var {n:Nat}:Fin n→Term n
  | app {m n:Nat}:Code n→(Fin n→Term m)→Term m
end

mutual
def evalCode : {n:Nat}→Code n→Args n→Nat
  | _,.zero,_=>0
  | _,.succ,x=>x 0+1
  | _,.add,x=>x 0+x 1
  | _,.mul,x=>x 0*x 1
  | _,.len,x=>(x 0).size
  | _,.msp,x=>BinaryPVCut.msp (x 0) (x 1)
  | _,.smash,x=>BinaryPVCut.smash (x 0) (x 1)
  | _,.compose t,x=>evalTerm t x
  | _,.notation g h0 h1 b,x=>recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) (tail x) (x 0)
def evalTerm : {n:Nat}→Term n→Args n→Nat
  | _,.var j,x=>x j
  | _,.app f t,x=>evalCode f (fun j=>evalTerm (t j) x)
end

theorem push_tail {n:Nat}(v:Nat)(x:Args n):tail (push v x)=x:=by
  funext j;rfl
theorem push_zero {n:Nat}(v:Nat)(x:Args n):push v x 0=v:=rfl
theorem notation_bound {n:Nat}(g:Code n)(h0 h1:Code (n+2))(b:Code (n+1))(x:Args (n+1)):
    evalCode (.notation g h0 h1 b) x≤evalCode b x:=by
  change recValue _ _ _ _ (tail x) (x 0)≤_
  have hx:push (x 0) (tail x)=x:=by funext j;cases j using Fin.cases <;> rfl
  simpa only [hx] using recValue_bound (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) (tail x) (x 0)

mutual
theorem code_good : {n:Nat}→(c:Code n)→Good (evalCode c)
  | _,.zero=>fun _ _=>retained_const 0
  | _,.succ=>fun x hx=>retained_succ (hx 0)
  | _,.add=>fun x hx=>retained_add (hx 0) (hx 1)
  | _,.mul=>fun x hx=>retained_mul (hx 0) (hx 1)
  | _,.len=>fun x hx=>retained_len (hx 0)
  | _,.msp=>fun x hx=>retained_msp (g:=x 1) (hx 0)
  | _,.smash=>fun x hx=>retained_smash (hx 0) (hx 1)
  | _,.compose t=>term_good t
  | _,.notation g h0 h1 b=>good_bounded _ _ (code_good b) (notation_bound g h0 h1 b)
theorem term_good : {n:Nat}→(t:Term n)→Good (evalTerm t)
  | _,.var j=>good_var j
  | _,.app f t=>good_comp (evalCode f) (fun j=>evalTerm (t j)) (code_good f) (fun j=>term_good (t j))
end

def cutCode {n:Nat}(c:Code n)(x:Fin n→BNum):BNum:=
  applyGood (evalCode c) (code_good c) x
def cutTerm {n:Nat}(t:Term n)(x:Fin n→BNum):BNum:=
  applyGood (evalTerm t) (term_good t) x

theorem cutTerm_seq {n:Nat}(t:Term n)(x:Fin n→Nat→Nat)(hx:∀j,Retained (x j)):
    (cutTerm t (fun j=>ofRetained (x j) (hx j))).val=ofSeq (fun i=>evalTerm t (fun j=>x j i)):=
  applyGood_seq _ _ x hx

theorem cutCode_seq {n:Nat}(c:Code n)(x:Fin n→Nat→Nat)(hx:∀j,Retained (x j)):
    (cutCode c (fun j=>ofRetained (x j) (hx j))).val=ofSeq (fun i=>evalCode c (fun j=>x j i)):=
  applyGood_seq _ _ x hx

#print axioms recValue_bound
#print axioms recValue_zero
#print axioms recValue_even
#print axioms recValue_odd
#print axioms notation_bound
#print axioms code_good
#print axioms term_good
#print axioms cutTerm_seq
#print axioms cutCode_seq
end
end ATG.BinaryPVFormation
