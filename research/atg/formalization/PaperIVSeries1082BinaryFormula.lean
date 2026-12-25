import PaperIVSeries1082BinaryCandidate

namespace ATG.PaperIVSeries1082
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1080.Candidate ATG.PaperIVSeries1081.Candidate
open ATG.TwoSorted PaperI.NativeFormula
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def three : E := succ (succ one)
def sqAreaT (q : E) : E := mul (mul q q) (succ q)
def slotT (q r a b k : E) : E := add (add (mul r (sqAreaT q)) (mul (add (mul a q) b) (succ q))) k
def pbitT (q r a b k : E) : P := bit (slotT q r a b k) 0
def outputT (q r a b : E) : P := pbitT q r a b q
def AT (q i a b : E) : P := outputT q (mul three i) a b
def SqT (q i a b : E) : P := outputT q (succ (mul three i)) a b
def BMT (q i a b : E) : P := outputT q (succ (succ (mul three i))) a b

def localMulT (q r : E) (U V : E→E→P) : P :=
  all q fun a=>imp (lt a q) (all q fun b=>imp (lt b q)
    (PaperI.NativeFormula.and (PaperI.NativeFormula.not (pbitT q r a b zero))
      (all q fun k=>imp (lt k q) (iff (pbitT q r a b (succ k))
        (xorT (pbitT q r a b k) (PaperI.NativeFormula.and (U a k) (V k b)))))))

/-- Only the input length l, not its decoded magnitude, is a number.
Input X (string 2) is MSB-first with its actual final length marker.
W (string 0) supplies all prefix-power matrices and cumulative parity bits.
E (string 1) is the same literal code as in the unary theorem. -/
def binTraceF : Formula :=
  let q:=free 0
  let l:=free 1
  let b:=free 2
  let r:=mul three l
  let ar:=mul (add r three) (sqAreaT q)
  (conj [lt zero q,eq (len 1) (succ (codeAreaT q)),bit (codeAreaT q) 1,
    eq (len 2) (succ l),bit l 2,
    eq (len 0) (succ ar),bit ar 0,le b one,
    all q (fun a=>imp (lt a q) (all q fun z=>imp (lt z q) (iff (AT q zero a z) (eq a z)))),
    all l (fun i=>imp (lt i l) (conj [
      localMulT q (succ (mul three i)) (AT q i) (AT q i),
      localMulT q (succ (succ (mul three i))) (SqT q i) (bulkT q),
      all q (fun a=>imp (lt a q) (all q fun z=>imp (lt z q)
        (iff (AT q (succ i) a z) (PaperI.NativeFormula.or
          (PaperI.NativeFormula.and (bit i 2) (BMT q i a z))
          (PaperI.NativeFormula.and (PaperI.NativeFormula.not (bit i 2)) (SqT q i a z))))))])),
    localMulT q (succ r) (fun a k=>PaperI.NativeFormula.and (eq a zero) (leftT k)) (AT q l),
    localMulT q (succ (succ r)) (outputT q (succ r)) (fun k z=>PaperI.NativeFormula.and (eq z zero) (rightT q k)),
    iff (outputT q (succ (succ r)) zero zero) (eq b one)]) 0

def binStrEnv (E X W : List Bool) : SEnv listModel :=
  fun j=>if j=0 then W else if j=1 then E else X

theorem binary_trace_exact (q l b : Nat) (E X W : List Bool) :
    Eval listModel (numEnv q l b) (binStrEnv E X W) binTraceF ↔ binLocal q l b E X W := by
  simp only [binTraceF,binLocal,cvalid,conj,localMulT,localMul,A,Sq,BM,output,pbit,slot,sqArea,
    AT,SqT,BMT,outputT,pbitT,slotT,sqAreaT,three,codeArea,codeAreaT,bulk,bulkT,left,leftT,right,rightT,
    Xor,xorT,numEnv,binStrEnv,listModel,bitAt,all,free,zero,one,add,mul,succ,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,imp,iff,Eval,evalTerm,push,
    Nat.reduceSub,Nat.reduceAdd,Nat.one_ne_zero,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,
    if_true,if_false,true_and,and_true]
  simp [Nat.lt_iff_le_and_ne,and_imp,← iff_iff_implies_and_implies,and_assoc]

theorem literal_binary_candidate_sound (q l b : Nat) (E X W : List Bool)
    (h : Eval listModel (numEnv q l b) (binStrEnv E X W) binTraceF) :
    stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) (binPrefix X l)=(b:F₂) :=
  binary_candidate_sound _ _ _ _ _ _ ((binary_trace_exact _ _ _ _ _ _).mp h)

end ATG.PaperIVSeries1082
