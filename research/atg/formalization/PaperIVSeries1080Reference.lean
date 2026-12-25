import PaperIVSeries1079Check
import PaperINativeFormula

/-! Literal unary-index reference checker. All numeric fields are bounded
by a fixed polynomial in the represented index, and all capped powers
are certified by an explicit rectangular one-hot table. No variable
exponent or target-function symbol occurs in the old-language formula. -/
namespace ATG.PaperIVSeries1080
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1079
open ATG.PaperIVSeries1078 ATG.PaperIVSeries1077

def B (n : Nat) : Nat := capBound n

def addr (n i tag v : Nat) : Nat := (i*(B n+5)+tag)*(B n+1)+v

def area (n t : Nat) : Nat := (t+1)*(B n+5)*(B n+1)

def read (n i tag v : Nat) (w : List Bool) : Prop :=
  bitAt w (addr n i tag v)

def numEnv (n t b : Nat) : NEnv listModel := fun i =>
  if i=0 then n else if i=1 then t else b

def four : E := add (add one one) (add one one)
def five : E := succ four
def two : E := add one one
def three : E := succ two
def ten : E := add (add five four) one
def Bterm (n : E) : E :=
  succ (mul (mul two (succ n))
    (add (mul four (mul (succ n) (succ n))) ten))

def aterm (n i tag v : E) : E :=
  add (mul (add (mul i (add (Bterm n) five)) tag) (succ (Bterm n))) v

def cell (n i tag v : E) : P := bit (aterm n i tag v) 0

def powcell (n i k v : E) : P := cell n i (add four k) v

def capterm (n q : E) : E := succ (mul (mul two (succ n)) q)

def cmin (n q v u : E) : P :=
  or (and (le (mul ten u) (capterm n q)) (eq v (mul ten u)))
     (and (le (capterm n q) (mul ten u)) (eq v (capterm n q)))

/-- Literal local quotient graph: qv≤x<(v+1)q, with q>0. -/
def quotGraph (q x v : E) : P :=
  and (le (mul q v) x) (lt x (mul q (succ v)))

/-- W is one marked word; numeric indices 0=n,1=last stage t,2=bit b.
Tags 0,1,2,3 store p,q,x,y; tag 4+k stores min(cap,10^k).
Every field is one-hot and every power row checks its predecessor. -/

def conj : List P → P
  | [] => fun _=>.truth
  | p::ps => PaperI.NativeFormula.and p (conj ps)

def stageBody (n t b bound i p q x y : E) : P :=
  imp (conj [cell n i zero p,cell n i one q,cell n i two x,cell n i three y])
    (conj [
      lt zero q,le p q,le (capterm n q) bound,
      powcell n i zero one,powcell n i q x,powcell n i x y,
      all bound (fun k=>imp (lt k bound)
        (all bound fun u=>all bound fun v=>
          imp (PaperI.NativeFormula.and (powcell n i k u) (powcell n i (succ k) v)) (cmin n q v u))),
      imp (lt i t) (conj [lt y (capterm n q),cell n (succ i) one y,
        existsN bound (fun r=>conj [eq (mul q r) y,
          le (succ (mul p r)) bound,cell n (succ i) zero (succ (mul p r))])]),
      imp (eq i t) (conj [eq y (capterm n q),
        existsN (mul (succ n) bound) (fun v=>existsN (mul (succ n) bound) (fun u=>
          conj [quotGraph q (mul (succ n) p) v,quotGraph q (mul n p) u,eq v (add u b)]))])])

def referenceFormula : Formula :=
  let n:=free 0
  let t:=free 1
  let b:=free 2
  let bound:=Bterm n
  let ar:=mul (mul (succ t) (add bound five)) (succ bound)
  (conj [eq (len 0) (succ ar),bit ar 0,le t (add n two),le b one,
    cell n zero zero one,cell n zero one ten,
    all t (fun i=>all (add bound four) fun tag=>
      existsN bound fun v=>all bound fun u=>iff (cell n i tag u) (eq u v)),
    all t (fun i=>all bound fun p=>all bound fun q=>all bound fun x=>all bound fun y=>
      stageBody n t b bound i p q x y)]) 0

/-- Semantic local assertion mirrors the literal checker: actual reads
and bounded multiplication, not evaluator functions. -/
def RefLocal (n t b : Nat) (w : List Bool) : Prop :=
  w.length=area n t+1 ∧ bitAt w (area n t) ∧ t≤n+2 ∧ b≤1 ∧
  read n 0 0 1 w ∧ read n 0 1 10 w ∧
  (∀ i≤t,∀ tag≤B n+4,∃ v≤B n,∀ u≤B n,read n i tag u w↔u=v) ∧
  (∀ i≤t,∀ p≤B n,∀ q≤B n,∀ x≤B n,∀ y≤B n,
    read n i 0 p w → read n i 1 q w → read n i 2 x w → read n i 3 y w →
    0<q ∧ p≤q ∧ cap n q≤B n ∧
    read n i 4 1 w ∧ read n i (4+q) x w ∧ read n i (4+x) y w ∧
    (∀ k<B n,∀ u≤B n,∀ v≤B n,
      read n i (4+k) u w → read n i (4+(k+1)) v w → v=min (cap n q) (10*u)) ∧
    (i<t → y<cap n q ∧ read n (i+1) 1 y w ∧
      ∃ r≤B n,q*r=y ∧ p*r+1≤B n ∧ read n (i+1) 0 (p*r+1) w) ∧
    (i=t → y=cap n q ∧ ∃ v≤(n+1)*B n,∃ u≤(n+1)*B n,
      q*v≤(n+1)*p ∧ (n+1)*p<q*(v+1) ∧
      (q*u≤n*p ∧ n*p<q*(u+1)) ∧ v=u+b))

theorem reference_formula_exact (n t b : Nat) (w : List Bool) :
    Eval listModel (numEnv n t b) (fun _=>w) referenceFormula ↔ RefLocal n t b w := by
  simp [referenceFormula,stageBody,conj,RefLocal,area,read,addr,B,capBound,pairBound,cap,
    numEnv,listModel,bitAt,aterm,Bterm,four,five,two,three,ten,cell,powcell,capterm,cmin,quotGraph,
    all,existsN,free,zero,one,add,mul,succ,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,PaperI.NativeFormula.not,iff,
    Eval,evalTerm,push,min_relation,Nat.lt_iff_le_and_ne,and_imp,pow_two,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,and_assoc,← iff_iff_implies_and_implies]
  -- The old-language biconditional is a pair of implications; the
  -- displayed semantic matrix uses ordinary iff.
  done

end ATG.PaperIVSeries1080
