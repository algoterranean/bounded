import PaperIPumpingCopyOrder1076

/-! Actual link field syntax. Old upper root a, lower root b. A parent
outside the replaced subtree redirects its old a-child to copy 0, or to b
if no context copies. A context parent redirects its old b-child to the
next copy's a, or b if last. All remaining edges stay in their own block. -/
namespace ATG.PaperIPumpingCopyLinks1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
open ATG.MonotoneTV0 ATG.GuardedResourcePrograms
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingCopyOrigin1075
open ATG.PaperIPumpingCopyRank1075 ATG.PaperIPumpingCopyDense1075
noncomputable section
set_option maxHeartbeats 2500000

def Routed (M:Model)(k a b tag j d tag' j' r':M.Num):Prop:=
  (tag=M.zero∧
    ((d≠a∧tag'=M.zero∧j'=M.zero∧r'=d)∨
      (d=a∧((k=M.zero∧tag'=nv M 2∧j'=M.zero∧r'=b)∨
        (k≠M.zero∧tag'=M.one∧j'=M.zero∧r'=a)))))∨
  (tag=M.one∧
    ((d≠b∧tag'=M.one∧j'=j∧r'=d)∨
      (d=b∧((strict M (suc M j) k∧tag'=M.one∧j'=suc M j∧r'=a)∨
        (suc M j=k∧tag'=nv M 2∧j'=M.zero∧r'=b)))))∨
  (tag=nv M 2∧tag'=nv M 2∧j'=M.zero∧r'=d)

def routeF (k a b tag j d tag' j' r':E):P:=
  or (conj [eq tag (lit 0),
      or (conj [neg (eq d a),eq tag' (lit 0),eq j' (lit 0),eq r' d])
        (conj [eq d a,
          or (conj [eq k (lit 0),eq tag' (lit 2),eq j' (lit 0),eq r' b])
            (conj [neg (eq k (lit 0)),eq tag' (lit 1),eq j' (lit 0),eq r' a])])])
    (or (conj [eq tag (lit 1),
      or (conj [neg (eq d b),eq tag' (lit 1),eq j' j,eq r' d])
        (conj [eq d b,
          or (conj [lt (add j (lit 1)) k,eq tag' (lit 1),eq j' (add j (lit 1)),eq r' a])
            (conj [eq (add j (lit 1)) k,eq tag' (lit 2),eq j' (lit 0),eq r' b])])])
      (conj [eq tag (lit 2),eq tag' (lit 2),eq j' (lit 0),eq r' d]))

def originF (t tag j r:E):P:=bit (originE t tag j r) 1
def fieldF (r f v:E):P:=bit (pair (pair r f) v) 0

/-- Actual old-edge lookup and routing to the exact new origin tuple. -/
def edgeF (h k a b t f v:E):P:=
  ex (lit 2) fun tag=>ex k fun j=>ex h fun r=>
  ex (lit 2) fun tag' =>ex k fun j'=>ex h fun r'=>ex h fun d=>
    conj [originF t tag j r,originF v tag' j' r',lt d h,
      fieldF r (lit 6) (lit 1),fieldF r f d,routeF k a b tag j d tag' j' r']

def leafF (h k t:E):P:=
  ex (lit 2) fun tag=>ex k fun j=>ex h fun r=>
    conj [originF t tag j r,fieldF r (lit 6) (lit 0)]

def linkF (h k a b t f v:E):P:=
  or (conj [eq f (lit 3),
    or (conj [eq t (lit 0),eq v (lit 0)])
      (conj [neg (eq t (lit 0)),or (edgeF h k a b v (lit 4) t) (edgeF h k a b v (lit 5) t)])])
    (conj [or (eq f (lit 4)) (eq f (lit 5)),
      or (conj [eq v (lit 0),leafF h k t]) (edgeF h k a b t f v)])

/-- All bounds explicit in the semantic relation, so no origin or old
field witness can be supplied by an unbounded search. -/
def NewEdge (M:Model)(h k a b:M.Num)(P Q:M.Str)(t f v:M.Num):Prop:=
  ∃ tag,M.le tag (nv M 2)∧∃ j,M.le j k∧∃ r,M.le r h∧
  ∃ tag',M.le tag' (nv M 2)∧∃ j',M.le j' k∧∃ r',M.le r' h∧
  ∃ d,M.le d h∧
    M.bit (originIdx M t tag j r) Q ∧ M.bit (originIdx M v tag' j' r') Q ∧
    strict M d h∧pbit M P r 6 M.one∧M.bit (idxM M r f d) P∧
    Routed M k a b tag j d tag' j' r'

def NewLeaf (M:Model)(h k:M.Num)(P Q:M.Str)(t:M.Num):Prop:=
  ∃ tag,M.le tag (nv M 2)∧∃ j,M.le j k∧∃ r,M.le r h∧
    M.bit (originIdx M t tag j r) Q∧pbit M P r 6 M.zero

def LinkSem (M:Model)(h k a b:M.Num)(P Q:M.Str)(t f v:M.Num):Prop:=
  (f=nv M 3∧((t=M.zero∧v=M.zero)∨
    (t≠M.zero∧(NewEdge M h k a b P Q v (nv M 4) t∨NewEdge M h k a b P Q v (nv M 5) t))))∨
  ((f=nv M 4∨f=nv M 5)∧
    ((v=M.zero∧NewLeaf M h k P Q t)∨NewEdge M h k a b P Q t f v))

/-- Free numerals [bit index,new count,old count,k,a,b,field cap].
Strings [original parse, exact origin table]. -/
def linkSelector : Formula:=
  let N:=free 1
  let h:=free 2
  let k:=free 3
  let a:=free 4
  let b:=free 5
  let cap:=free 6
  (ex N fun t=>ex (lit 5) fun f=>ex cap fun v=>
    conj [lt t N,eq (free 0) (pair (pair t f) v),linkF h k a b t f v]) 0

def linkEnv (M:Model)(N h k a b C:M.Num):NEnv M:=
  fun n=>if n=0 then N else if n=1 then h else if n=2 then k else if n=3 then a else if n=4 then b else C

theorem selector_exact (M:Model)(HV:Satisfies M V0.Axiom)(N h k a b C w:M.Num)(P Q:M.Str):
    Eval M (push w (linkEnv M N h k a b C)) (pairEnv P Q) linkSelector ↔
      ∃ t,M.le t N∧∃ f,M.le f (nv M 5)∧∃ v,M.le v C∧
       strict M t N∧w=idxM M t f v∧LinkSem M h k a b P Q t f v:=by
  let A:=basic_facts M HV (pairEnv P Q)
  have h1:=nv_one A HV (pairEnv P Q)
  simp only [linkSelector,linkEnv,linkF,edgeF,leafF,routeF,originF,fieldF,
    LinkSem,NewEdge,NewLeaf,Routed,ex,conj,eq,lt,add,lit,free,bit,neg,
    GrammarParseFormula.or,GrammarParseFormula.and,V0.lt,pair,originE,pairT_model,numVal_eq,
    Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,
    show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide,
    show (4:Nat)≠0 by decide,show (4:Nat)≠1 by decide,show (4:Nat)≠2 by decide,show (4:Nat)≠3 by decide,
    show (5:Nat)≠0 by decide,show (5:Nat)≠1 by decide,show (5:Nat)≠2 by decide,show (5:Nat)≠3 by decide,show (5:Nat)≠4 by decide,
    originIdx,pbit,idxM,strict,suc,h1,show nv M 0=M.zero from rfl,and_true]

#print axioms selector_exact
end
end ATG.PaperIPumpingCopyLinks1076
