import PaperIVSeries1079ModelReady
import PaperINativeFormula

namespace ATG.PaperIVSeries1080.Candidate
open ATG.TwoSorted PaperI.NativeFormula
open ATG.PaperIVSeries1077
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def codeArea (q : Nat) : Nat := q+q*q+q
def stAddr (q i j : Nat) : Nat := i*q+j
def parAddr (q n i j k : Nat) : Nat := (n+1)*q+(i*q+j)*(q+1)+k
def dotAddr (q n k : Nat) : Nat := (n+1)*q+n*q*(q+1)+k
def traceArea (q n : Nat) : Nat := dotAddr q n (q+1)

def state (W : List Bool) (q i j : Nat) : Prop := bitAt W (stAddr q i j)
def par (W : List Bool) (q n i j k : Nat) : Prop := bitAt W (parAddr q n i j k)
def dotted (W : List Bool) (q n k : Nat) : Prop := bitAt W (dotAddr q n k)
def left (E : List Bool) (j : Nat) : Prop := bitAt E j
def bulk (E : List Bool) (q k j : Nat) : Prop := bitAt E (q+k*q+j)
def right (E : List Bool) (q j : Nat) : Prop := bitAt E (q+q*q+j)
def Xor (a b : Prop) : Prop := (a∧¬b)∨(¬a∧b)

def cvalid (q : Nat) (E : List Bool) : Prop :=
  0<q ∧ E.length=codeArea q+1 ∧ bitAt E (codeArea q)

def CLocal (q n b : Nat) (E W : List Bool) : Prop :=
  cvalid q E ∧ W.length=traceArea q n+1 ∧ bitAt W (traceArea q n) ∧ b≤1 ∧
  (∀ j<q,state W q 0 j↔left E j) ∧
  (∀ i<n,∀ j<q,¬par W q n i j 0 ∧
    (∀ k<q,par W q n i j (k+1)↔Xor (par W q n i j k)
      (state W q i k ∧ bulk E q k j)) ∧
    (state W q (i+1) j↔par W q n i j q)) ∧
  ¬dotted W q n 0 ∧
  (∀ k<q,dotted W q n (k+1)↔Xor (dotted W q n k)
    (state W q n k ∧ right E q k)) ∧
  (dotted W q n q↔b=1)

def numEnv (q n b : Nat) : NEnv listModel := fun j=>if j=0 then q else if j=1 then n else b

def strEnv (E W : List Bool) : SEnv listModel := fun j=>if j=0 then W else E

def codeAreaT (q : E) : E := add (add q (mul q q)) q
def stT (q i j : E) : P := bit (add (mul i q) j) 0
def parT (q n i j k : E) : P :=
  bit (add (add (mul (succ n) q) (mul (add (mul i q) j) (succ q))) k) 0
def dotT (q n k : E) : E :=
  add (add (mul (succ n) q) (mul (mul n q) (succ q))) k
def dottedT (q n k : E) : P := bit (dotT q n k) 0
def leftT (j : E) : P := bit j 1
def bulkT (q k j : E) : P := bit (add (add q (mul k q)) j) 1
def rightT (q j : E) : P := bit (add (add q (mul q q)) j) 1
def xorT (a b : P) : P := PaperI.NativeFormula.or
  (PaperI.NativeFormula.and a (PaperI.NativeFormula.not b))
  (PaperI.NativeFormula.and (PaperI.NativeFormula.not a) b)
def conj : List P→P
  | [] => fun _=>.truth
  | a::l => PaperI.NativeFormula.and a (conj l)

def validF : Formula :=
  let q:=free 0
  (conj [lt zero q,eq (len 1) (succ (codeAreaT q)),bit (codeAreaT q) 1]) 0

/-- Numerals q,n,b at free indices 0,1,2, candidate E=1 and complete
row/parity chronology W=0. Dot products are checked by genuine cumulative
parity bits, not a parity oracle or externally asserted matrix power. -/
def traceF : Formula :=
  let q:=free 0
  let n:=free 1
  let b:=free 2
  let ar:=dotT q n (succ q)
  (conj [lt zero q,eq (len 1) (succ (codeAreaT q)),bit (codeAreaT q) 1,
    eq (len 0) (succ ar),bit ar 0,le b one,
    all q (fun j=>imp (lt j q) (iff (stT q zero j) (leftT j))),
    all n (fun i=>imp (lt i n) (all q (fun j=>imp (lt j q)
      (conj [PaperI.NativeFormula.not (parT q n i j zero),
        all q (fun k=>imp (lt k q)
          (iff (parT q n i j (succ k))
            (xorT (parT q n i j k) (PaperI.NativeFormula.and (stT q i k) (bulkT q k j))))),
        iff (stT q (succ i) j) (parT q n i j q)])))),
    PaperI.NativeFormula.not (dottedT q n zero),
    all q (fun k=>imp (lt k q)
      (iff (dottedT q n (succ k))
        (xorT (dottedT q n k) (PaperI.NativeFormula.and (stT q n k) (rightT q k))))),
    iff (dottedT q n q) (eq b one)]) 0

theorem valid_exact (q n b : Nat) (E W : List Bool) :
    Eval listModel (numEnv q n b) (strEnv E W) validF ↔ cvalid q E := by
  simp [validF,cvalid,conj,codeArea,codeAreaT,numEnv,strEnv,listModel,bitAt,free,zero,one,add,mul,
    succ,len,eq,lt,bit,PaperI.NativeFormula.and,Eval,evalTerm,Nat.lt_iff_le_and_ne]

theorem trace_exact (q n b : Nat) (E W : List Bool) :
    Eval listModel (numEnv q n b) (strEnv E W) traceF ↔ CLocal q n b E W := by
  simp only [traceF,CLocal,cvalid,conj,state,par,dotted,left,bulk,right,Xor,codeArea,traceArea,
    stAddr,parAddr,dotAddr,codeAreaT,stT,parT,dotT,dottedT,leftT,bulkT,rightT,xorT,numEnv,strEnv,listModel,
    bitAt,all,free,zero,one,add,mul,succ,len,eq,le,lt,bit,PaperI.NativeFormula.and,
    PaperI.NativeFormula.or,PaperI.NativeFormula.not,imp,iff,Eval,evalTerm,push,
    Nat.reduceSub,Nat.reduceAdd,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_true,if_false,true_and,and_true]
  simp [Nat.lt_iff_le_and_ne,and_imp,← iff_iff_implies_and_implies,and_assoc]

end ATG.PaperIVSeries1080.Candidate
