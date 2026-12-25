import GrammarParsePacked

/-! Literal bounded-number full ordered-tree checker. The seven
one-hot row fields are label, left/right span, parent, two children,
and internal-node flag. -/
namespace ATG.GrammarParseFormula
open ATG.TwoSorted ATG.GrammarParsePacked ATG.GrammarParseNodes
open ATG.GrammarRecords ATG.GrammarCYK ATG.GrammarArbitraryCYK
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings

abbrev E := Nat→NTerm
abbrev P := Nat→Formula
def free (i : Nat) : E := fun d=>.var (d+i)
def num : Nat→NTerm | 0=>.zero | k+1=>.add (num k) .one
def lit (k : Nat) : E := fun _=>num k
def add (a b : E) : E := fun d=>.add (a d) (b d)
def mul (a b : E) : E := fun d=>.mul (a d) (b d)
def eq (a b : E) : P := fun d=>.eq (a d) (b d)
def le (a b : E) : P := fun d=>.le (a d) (b d)
def lt (a b : E) : P := fun d=>V0.lt (a d) (b d)
def bit (a : E) (k : Nat) : P := fun d=>.bit (a d) k
def and (a b : P) : P := fun d=>.and (a d) (b d)
def or (a b : P) : P := fun d=>.or (a d) (b d)
def neg (a : P) : P := fun d=>.not (a d)
def imp (a b : P) : P := fun d=>.implies (a d) (b d)
def iff (a b : P) : P := fun d=>V0.iffB (a d) (b d)
def all (b : E) (p : E→P) : P := fun d=>
  .allLE (b d) (p (fun e=>.var (e-(d+1))) (d+1))
def ex (b : E) (p : E→P) : P := fun d=>
  .someLE (b d) (p (fun e=>.var (e-(d+1))) (d+1))
def allLt (b : E) (p : E→P) : P := all b (fun j=>imp (lt j b) (p j))
def pair (a b : E) : E := fun d=>pairT (a d) (b d)
def idxE (a b c : E) : E := pair (pair a b) c
def fp (j k x : E) : P := bit (idxE j k x) 0
def fb (j : E) (k : Nat) (x : E) : P := fp j (lit k) x

def conj : List P → P
  | [] => fun _=>.truth
  | a::r => and a (conj r)

/-- q=0,n=1,N=2; P,F,T,B=0,1,2,3. -/
def parseMatrix : Formula :=
  let q:=free 0
  let n:=free 1
  let N:=free 2
  let L:=add (add (add q n) N) (lit 1)
  (conj [
    lt (lit 0) n,
    eq (add N (lit 1)) (mul (lit 2) n),
    allLt N (fun j=>all (lit 6) fun k=>ex L fun v=>all L fun x=>iff (fp j k x) (eq x v)),
    allLt N (fun j=>or (fb j 6 (lit 0)) (fb j 6 (lit 1))),
    fb (lit 0) 0 (lit 0), fb (lit 0) 1 (lit 0), fb (lit 0) 2 n, fb (lit 0) 3 (lit 0),
    allLt N (fun j=>
      ex L fun a=>ex L fun i=>ex L fun k=>ex L fun p=>ex L fun l=>ex L fun r=>ex L fun b=>
      conj [fb j 0 a,fb j 1 i,fb j 2 k,fb j 3 p,fb j 4 l,fb j 5 r,fb j 6 b,
        lt a q,lt i k,le k n,
        or (conj [eq b (lit 0),eq k (add i (lit 1)),
              or (and (bit i 1) (bit (pair a (lit 1)) 2))
                (and (neg (bit i 1)) (bit (pair a (lit 0)) 2))])
           (conj [eq b (lit 1),lt j l,lt l N,lt j r,lt r N,neg (eq l r),
              fb l 3 j,fb r 3 j,fb l 1 i,fb r 2 k,
              ex L (fun s=>ex L fun aL=>ex L fun aR=>
                conj [fb l 2 s,fb r 1 s,fb l 0 aL,fb r 0 aR,bit (idxE a aL aR) 3])]),
        or (eq j (lit 0)) (conj [lt p j,fb p 6 (lit 1),or (fb p 4 j) (fb p 5 j)])])]) 0

def PackedRow (q n N : Nat) (P F T B : List Bool) (j : Nat) : Prop :=
  ∃ a≤cap q n N,∃ i≤cap q n N,∃ k≤cap q n N,∃ p≤cap q n N,
  ∃ l≤cap q n N,∃ r≤cap q n N,∃ b≤cap q n N,
  pbit P j 0 a ∧ pbit P j 1 i ∧ pbit P j 2 k ∧ pbit P j 3 p ∧
  pbit P j 4 l ∧ pbit P j 5 r ∧ pbit P j 6 b ∧
  a<q ∧ i<k ∧ k≤n ∧
  (((b=0 ∧ k=i+1 ∧
       ((rawBit i F ∧ rawBit (pairN a 1) T) ∨ (¬rawBit i F ∧ rawBit (pairN a 0) T))) ∨
    (b=1 ∧ j<l ∧ l<N ∧ j<r ∧ r<N ∧ l≠r ∧
      pbit P l 3 j ∧ pbit P r 3 j ∧ pbit P l 1 i ∧ pbit P r 2 k ∧
      ∃ s≤cap q n N, ∃ aL≤cap q n N, ∃ aR≤cap q n N,
        pbit P l 2 s ∧ pbit P r 1 s ∧ pbit P l 0 aL ∧ pbit P r 0 aR ∧
          rawBit (idx a aL aR) B)) ∧
    (j=0 ∨ p<j ∧ pbit P p 6 1 ∧ (pbit P p 4 j ∨ pbit P p 5 j)))

def PackedCheck (q n N : Nat) (P F T B : List Bool) : Prop :=
  0<n ∧ N+1=2*n ∧ Shape q n N P ∧
    (pbit P 0 0 0 ∧ pbit P 0 1 0 ∧ pbit P 0 2 n ∧ pbit P 0 3 0) ∧
    ∀ j<N,PackedRow q n N P F T B j

def numEnv (q n N : Nat) : NEnv stdModel := fun i=>if i=0 then q else if i=1 then n else N
def strEnv (P F T B : List Bool) : SEnv stdModel :=
  fun i=>if i=0 then P else if i=1 then F else if i=2 then T else B

/-- Decode the actual explicit formula, not an axiomatized semantic checker. -/
theorem parseMatrix_standard (q n N : Nat) (P F T B : List Bool) :
    Eval stdModel (numEnv q n N) (strEnv P F T B) parseMatrix ↔ PackedCheck q n N P F T B := by
  simp only [parseMatrix,conj,free,lit,num,add,mul,eq,le,lt,bit,and,or,neg,imp,iff,all,ex,allLt,pair,idxE,fp,fb,V0.lt,V0.iffB,Eval]
  simp only [eval_pair]
  simp only [evalTerm,stdModel,push,numEnv,strEnv,if_pos,Nat.one_ne_zero,if_false]
  unfold PackedCheck Shape PackedRow pbit idx cap
  simp only [Nat.lt_iff_le_and_ne,true_and,and_true]
  constructor
  · rintro ⟨hn,hN,hs,hb,h0,h1,h2,h3,hr⟩
    refine ⟨hn,hN,⟨?_,?_⟩,⟨h0,h1,h2,h3⟩,?_⟩
    · intro j hj k hk
      obtain ⟨v,hv,h⟩ := hs j hj.1 hj k hk
      exact ⟨v,hv,fun x hx=>⟨(h x hx).1,(h x hx).2⟩⟩
    · intro j hj; exact hb j hj.1 hj
    · intro j hj; exact hr j hj.1 hj
  · rintro ⟨hn,hN,⟨hs,hb⟩,⟨h0,h1,h2,h3⟩,hr⟩
    refine ⟨hn,hN,?_,?_,h0,h1,h2,h3,?_⟩
    · intro j hj hj' k hk
      obtain ⟨v,hv,h⟩ := hs j hj' k hk
      exact ⟨v,hv,fun x hx=>⟨(h x hx).mp,(h x hx).mpr⟩⟩
    · intro j _ hj; exact hb j hj
    · intro j _ hj; exact hr j hj

#print axioms parseMatrix_standard
end ATG.GrammarParseFormula
