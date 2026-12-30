import TokenTrace
import Dispatcher
namespace D2594
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVGrammarBits ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVNamedPower
open D2554.Formed D2562 D2578 D2586
noncomputable section
open Classical
set_option maxHeartbeats 3000000

def widthT {n:Nat}(s:Term n):Term n:=.app clockMul ![frameT s,s]
def radixT {n:Nat}(s:Term n):Term n:=sh (widthT s) one
def radix (s:Nat):Nat:=2^(4*s.size*s.size)

theorem radixT_exact {n:Nat}(s:Term n)(e:Args n):
  evalTerm (radixT s) e=radix (evalTerm s e):=by
  change 2^((evalTerm (widthT s) e).size*Nat.size 1)=_
  have he:(evalTerm (widthT s) e).size=4*(evalTerm s e).size*(evalTerm s e).size:=by
    change (evalCode clockMul (fun j=>evalTerm (![frameT s,s] j) e)).size=_
    rw [eval_vec2,clockMul_exact,frame_exact]
  rw [he,Nat.size_one,Nat.mul_one];rfl

def packTerms {n:Nat}(s:Term n):List (Term n)→Term n
  | []=>z
  | a::as=>add a (mul (radixT s) (packTerms s as))
theorem packTerms_exact {n:Nat}(s:Term n)(as:List (Term n))(e:Args n):
  evalTerm (packTerms s as) e=D2570.pack (radix (evalTerm s e)) (as.map (fun t=>evalTerm t e)):=by
  induction as with
  | nil=>rfl
  | cons a as ih=>
    change evalTerm a e+evalTerm (radixT s) e*evalTerm (packTerms s as) e=_
    rw [ih,radixT_exact];rfl

def insertT {n:Nat}(s c j:Term n):Term n:=
  chooseT (bitT c j) c (add c (sh (indexClockT s j) one))

theorem insertT_exact {n:Nat}(s c j:Term n)(e:Args n)
    (hj:evalTerm j e≤(evalTerm s e).size):
    evalTerm (insertT s c j) e=insert (evalTerm c e) (evalTerm j e):=by
  rw [insertT,chooseT_eval,bitT_eval]
  change (if bitAt (evalTerm c e) (evalTerm j e)=0 then
    evalTerm c e+2^((evalTerm (indexClockT s j) e).size*Nat.size 1)
    else evalTerm c e)=_
  rw [indexClock_exact,Nat.min_eq_right hj,Nat.size_one,Nat.mul_one]
  unfold insert
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bitAt msp
  rcases Nat.mod_two_eq_zero_or_one (evalTerm c e / 2^(evalTerm j e)) with h|h <;>simp [h]

def maxT {n:Nat}(a b:Term n):Term n:=chooseT (leT a b) b a
theorem maxT_exact {n:Nat}(a b:Term n)(e:Args n):
  evalTerm (maxT a b) e=max (evalTerm a e) (evalTerm b e):=by
  rw [maxT,chooseT_eval,leT_eval]
  by_cases h:evalTerm a e≤evalTerm b e
  · simp [h,Nat.max_eq_right h]
  · simp [h,Nat.max_eq_left (by omega:evalTerm b e≤evalTerm a e)]

def encode (s:Nat)(st:TState):Nat:=
  D2570.pack (radix s) [st.mode,st.name,st.sign,st.clause,st.maximum,st.count,st.db]

-- Token machine takes explicit current state fields (mode,name,sign,
-- clause,max,count,db), token and paid width descriptor s.
def m :Term 9:=.var 0
def j :Term 9:=.var 1
def b :Term 9:=.var 2
def c :Term 9:=.var 3
def n :Term 9:=.var 4
def k :Term 9:=.var 5
def q :Term 9:=.var 6
def tok :Term 9:=.var 7
def sw :Term 9:=.var 8
def fourT {n:Nat}:Term n:=succ three
def fiveT {n:Nat}:Term n:=succ fourT
def mkState (m j b c n k q:Term 9):Term 9:=packTerms sw [m,j,b,c,n,k,q]
def readyT (n k q:Term 9):Term 9:=mkState z z z z n k q
def insideT (c n k q:Term 9):Term 9:=mkState one z z c n k q
def namingT (j b c n k q:Term 9):Term 9:=mkState two j b c n k q
def badT :Term 9:=mkState three z z z z z z
def nextIndex :Term 9:=add (mul two j) b
def tokenAction : Term 9:=
  chooseT (eqT m z)
    (chooseT (eqT tok z) (insideT z n k q) badT)
    (chooseT (eqT m one)
      (chooseT (eqT tok one) (readyT n (succ k) (addRow sw k q c))
        (chooseT (eqT tok two) (namingT z one c n k q)
          (chooseT (eqT tok three) (namingT z z c n k q) badT)))
      (chooseT (eqT m two)
        (chooseT (eqT tok fourT) (namingT (succ j) b c n k q)
          (chooseT (mul (eqT tok fiveT) (leT one j))
            (insideT (insertT sw c nextIndex) (maxT n j) k q) badT))
        badT))
def tokenCode : Code 9:=.compose tokenAction

theorem mkState_exact (m j b c n k q:Term 9)(e:Args 9):
  evalTerm (mkState m j b c n k q) e=encode (evalTerm sw e)
    ⟨evalTerm m e,evalTerm j e,evalTerm b e,evalTerm c e,evalTerm n e,evalTerm k e,evalTerm q e⟩:=by
  rw [mkState,packTerms_exact]
  rfl

theorem readyT_exact (n k q:Term 9)(e:Args 9):
  evalTerm (readyT n k q) e=encode (evalTerm sw e) (ready (evalTerm n e) (evalTerm k e) (evalTerm q e)):=by
  rw [readyT,mkState_exact];rfl
theorem insideT_exact (c n k q:Term 9)(e:Args 9):
  evalTerm (insideT c n k q) e=encode (evalTerm sw e) (inside (evalTerm c e) (evalTerm n e) (evalTerm k e) (evalTerm q e)):=by
  rw [insideT,mkState_exact];rfl
theorem namingT_exact (j b c n k q:Term 9)(e:Args 9):
  evalTerm (namingT j b c n k q) e=encode (evalTerm sw e) (naming (evalTerm j e) (evalTerm b e) (evalTerm c e) (evalTerm n e) (evalTerm k e) (evalTerm q e)):=by
  rw [namingT,mkState_exact];rfl
theorem badT_exact (e:Args 9):evalTerm badT e=encode (evalTerm sw e) bad:=by
  rw [badT,mkState_exact];rfl

abbrev tokenEnv (st:TState)(t s:Nat):Args 9:=
  ![st.mode,st.name,st.sign,st.clause,st.maximum,st.count,st.db,t,s]

theorem tokenCode_exact (st:TState)(t s:Nat)
    (hk:st.count≤s.size)(hj:2*st.name+st.sign≤s.size):
  evalCode tokenCode (tokenEnv st t s)=encode s (tokenStep (B s) st t):=by
  let e:=tokenEnv st t s
  change evalTerm tokenAction e=_
  unfold tokenAction
  simp only [chooseT_eval,eqT_eval,readyT_exact,insideT_exact,namingT_exact,badT_exact]
  have he:=insertT_exact sw c nextIndex e hj
  have ha:=addRow_exact sw k q c e hk
  have hm:=maxT_exact n j e
  rw [he,ha,hm]
  -- All current fields are the explicit numeral arguments.
  change (if (if st.mode=0 then 1 else 0)=0 then
    (if (if st.mode=1 then 1 else 0)=0 then
      (if (if st.mode=2 then 1 else 0)=0 then encode s bad else
        if (if t=4 then 1 else 0)=0 then
          if evalTerm (mul (eqT tok fiveT) (leT one j)) e=0 then encode s bad
          else encode s (inside (insert st.clause (2*st.name+st.sign)) (max st.maximum st.name) st.count st.db)
        else encode s (naming (st.name+1) st.sign st.clause st.maximum st.count st.db))
      else if (if t=1 then 1 else 0)=0 then
        if (if t=2 then 1 else 0)=0 then
          if (if t=3 then 1 else 0)=0 then encode s bad
          else encode s (naming 0 0 st.clause st.maximum st.count st.db)
        else encode s (naming 0 1 st.clause st.maximum st.count st.db)
      else encode s (ready st.maximum (st.count+1) (st.db+st.clause*(B s)^st.count)))
    else if (if t=0 then 1 else 0)=0 then encode s bad else encode s (inside 0 st.maximum st.count st.db))=_
  have hguard:evalTerm (mul (eqT tok fiveT) (leT one j)) e=(if t=5 then 1 else 0)*(if 1≤st.name then 1 else 0):=by
    change evalTerm (eqT tok fiveT) e*evalTerm (leT one j) e=_
    rw [eqT_eval,leT_eval];rfl
  rw [hguard]
  unfold tokenStep
  by_cases h0:st.mode=0
  · by_cases ht:t=0 <;> simp [h0,ht]
  · by_cases h1:st.mode=1
    · by_cases ht1:t=1 <;> by_cases ht2:t=2 <;> by_cases ht3:t=3 <;> simp_all
    · by_cases h2:st.mode=2
      · by_cases h4:t=4
        · simp [h0,h1,h2,h4]
        · by_cases h5:t=5
          · by_cases hz:st.name=0
            · simp [h0,h1,h2,h4,h5,hz]
            · have hn:0<st.name:=by omega
              simp [h0,h1,h2,h4,h5,hz,hn]
          · simp [h0,h1,h2,h4,h5]
      · simp [h0,h1,h2]

#print axioms packTerms_exact
#print axioms insertT_exact
#print axioms tokenCode_exact
end
end D2594
