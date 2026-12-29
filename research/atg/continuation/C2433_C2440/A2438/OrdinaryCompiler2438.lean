import PairEncoding2438
import MachineRun2438
import StandardBridge2430
namespace ATG.C2438
open ATG.C2430 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVProof
open ATG.BinaryPVOpenInduction
open PNP.TM PNP.Strings PNP.Complexity
set_option maxHeartbeats 1000000

def addClock {n:Nat}(a b:Term n):Term n:=.app clockAdd ![a,b]
def mulClock {n:Nat}(a b:Term n):Term n:=.app clockMul ![a,b]
theorem addClock_exact {n:Nat}(a b:Term n)(x:Args n):
    (evalTerm (addClock a b) x).size=(evalTerm a x).size+(evalTerm b x).size := by
  change (evalCode clockAdd (fun j=>evalTerm (![a,b] j) x)).size=_
  rw [eval_vec2,clockAdd_exact]
theorem mulClock_exact {n:Nat}(a b:Term n)(x:Args n):
    (evalTerm (mulClock a b) x).size=(evalTerm a x).size*(evalTerm b x).size := by
  change (evalCode clockMul (fun j=>evalTerm (![a,b] j) x)).size=_
  rw [eval_vec2,clockMul_exact]

def cClock {n:Nat}:Nat→Term n
  | 0=>z
  | k+1=>addClock one (cClock k)
theorem cClock_exact {n:Nat}(k:Nat)(x:Args n):(evalTerm (cClock k) x).size=k := by
  induction k with
  | zero=>exact Nat.size_zero
  | succ k ih=>
    rw [cClock,addClock_exact,ih]
    change Nat.size 1+k=k+1
    rw [Nat.size_one,Nat.add_comm]

def polyClock {n:Nat}(p:Polynomial)(a:Term n):Term n :=
  match p with
  | []=>z
  | k::ps=>addClock (cClock k) (mulClock a (polyClock ps a))
theorem polyClock_exact {n:Nat}(p:Polynomial)(a:Term n)(x:Args n):
    (evalTerm (polyClock p a) x).size=Polynomial.eval p (evalTerm a x).size := by
  induction p with
  | nil=>exact Nat.size_zero
  | cons k ps ih=>
    rw [polyClock,addClock_exact,cClock_exact,mulClock_exact,ih]
    rfl

def wordClock {n:Nat}(a:Term n):Term n:=ms a one
theorem wordClock_exact {n:Nat}(a:Term n)(x:Args n)(s:BitString)(h:evalTerm a x=markNum s):
    (evalTerm (wordClock a) x).size=s.length := by
  change ((evalTerm a x)/2).size=_
  rw [h,markClock]

def tupleWord {n:Nat}:Term (n+1):=weaken (tupleMark n)
def fullInput {n:Nat}:Term (n+1):=pairT tupleWord (.var 0)
def certClock {n:Nat}(p:Polynomial):Term n:=polyClock p (wordClock (tupleMark n))
def certBound {n:Nat}(p:Polynomial):Term n:=sh (addClock (certClock p) one) one

theorem certClock_exact {n:Nat}(p:Polynomial)(x:Args n):
    (evalTerm (certClock p) x).size=Polynomial.eval p (rawTuple x).length := by
  rw [certClock,polyClock_exact,wordClock_exact _ _ _ (tupleMark_exact x)]
theorem certBound_exact {n:Nat}(p:Polynomial)(x:Args n):
    evalTerm (certBound p) x=2^(Polynomial.eval p (rawTuple x).length+1) := by
  change 2^((evalTerm (addClock (certClock p) one) x).size*Nat.size 1)=_
  rw [Nat.size_one,Nat.mul_one,addClock_exact,certClock_exact]
  change 2^(Polynomial.eval p (rawTuple x).length+Nat.size 1)=_
  rw [Nat.size_one]

theorem fullInput_exact {n:Nat}(x:Args n)(s:BitString):
    evalTerm (fullInput:Term (n+1)) (push (markNum s) x)=markNum (encodeSD (rawTuple x) s) := by
  apply pairT_exact
  · rw [tupleWord,eval_weaken]
    exact tupleMark_exact x
  · rfl

def timeClock {n:Nat}(p:Polynomial):Term (n+1):=polyClock p (wordClock fullInput)
def capClock {n:Nat}(p:Polynomial):Term (n+1):=
  mulClock (cClock 2) (addClock (wordClock fullInput) (timeClock p))

def packedInit {n k:Nat}(tm:TM k)(p:Polynomial):Term (n+1):=
  packT (capClock p) (fun i=>substTerm (fun _=>fullInput) (initTerms tm i))
def runFinal {n k:Nat}(tm:TM k)(p:Polynomial):Term (n+1):=
  substTerm (![timeClock p, capClock p, packedInit tm p]) (finalState tm)

theorem runFinal_exact {n k:Nat}(tm:TM k)(p:Polynomial)(x:Args n)(s:BitString):
    evalTerm (runFinal tm p) (push (markNum s) x)=
    let raw:=encodeSD (rawTuple x) s
    stateNum (steps tm (initConfig tm raw) (Polynomial.eval p raw.length)).state := by
  let w:Args (n+1):=push (markNum s) x
  let raw:=encodeSD (rawTuple x) s
  let t:=evalTerm (timeClock p) w
  let c:=evalTerm (capClock p) w
  have hi:evalTerm (fullInput:Term (n+1)) w=markNum raw:=fullInput_exact x s
  have hlen: (evalTerm (wordClock (fullInput:Term (n+1))) w).size=raw.length:=wordClock_exact _ _ _ hi
  have ht:t.size=Polynomial.eval p raw.length:=by
    change (evalTerm (timeClock p) w).size=_
    rw [timeClock,polyClock_exact,hlen]
  have hc:c.size=2*(raw.length+t.size):=by
    change (evalTerm (capClock p) w).size=_
    rw [capClock,mulClock_exact,cClock_exact,addClock_exact,hlen]
  have hp:evalTerm (packedInit tm p) w=pack c (enc (initConfig tm raw)):=by
    rw [packedInit,packT_exact]
    change pack c _=_
    congr 1
    funext i
    rw [eval_subst]
    change evalTerm (initTerms tm i) (fun _=>evalTerm fullInput w)=_
    rw [hi]
    exact congrFun (initTerms_exact tm raw) i
  have hcap: 2*(max (initConfig tm raw).tape.left.length (initConfig tm raw).tape.right.length+t.size)≤c.size:=by
    rw [hc]
    cases raw <;> simp [initConfig,initTape] <;> omega
  rw [runFinal,eval_subst]
  change evalTerm (finalState tm) _=_
  have he:evalSub (![timeClock p, capClock p, packedInit tm p]) w=
      push t ![c,pack c (enc (initConfig tm raw))] := by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>cases i using Fin.cases with
      | zero=>rfl
      | succ i=>have h:i=0:=Fin.eq_zero i;subst i; exact hp
  rw [he,finalState_exact tm (initConfig tm raw) c t hcap,ht]

def ordinaryTest {n k:Nat}(tm:TM k)(p q:Polynomial):OpenFormula (n+1):=
  .and (.not (.eq (.var 0) z))
    (.and (.le (len (.var 0)) (succ (len (weaken (certClock p)))))
      (.eq (runFinal tm q) (num k)))

theorem stateNum_accept {k:Nat}(s:MachineState k):stateNum s=k ↔ s=.halted .accept := by
  cases s with
  | running i=>
    constructor
    · intro h; exact False.elim (Nat.ne_of_lt i.isLt h)
    · intro h; cases h
  | halted h=>cases h <;> simp [stateNum]
  
theorem accepts_final {k:Nat}(tm:TM k)(raw:BitString)(T:Nat)(h:haltsIn tm raw T):
    accepts tm raw ↔ (steps tm (initConfig tm raw) T).state=.halted .accept := by
  obtain ⟨h,hh⟩:=h
  cases h with
  | accept=>exact ⟨fun _=>hh,fun _=>⟨T,hh⟩⟩
  | reject=>
    constructor
    · rintro ⟨j,hj⟩
      exact False.elim (PNP.TM.not_accept_and_reject tm raw j T hj hh)
    · intro hn;rw [hh] at hn;cases hn

theorem raw_tuple_same : {n : Nat} → (x : Args n) → rawTuple x = tupleEncode x
  | 0,_=>rfl
  | n+1,x=>congrArg (encodeSD (x 0).bits) (raw_tuple_same (tail x))

theorem ordinaryTest_sem {n k:Nat}(tm:TM k)(p q:Polynomial)(x:Args n)(w:Nat):
    standardEval (push w x) (ordinaryTest tm p q) ↔
    w≠0 ∧ w.size≤(evalTerm (certClock p) x).size+1 ∧
      evalTerm (runFinal tm q) (push w x)=evalTerm (num k) (push w x) := by
  simp only [ordinaryTest,standardEval]
  change (w≠0 ∧ w.size≤(evalTerm (weaken (certClock p)) (push w x)).size+1 ∧ _) ↔ _
  rw [eval_weaken]

/-- Complete compiler statement for the ordinary self-delimiting tuple
    verifier, given the actual preceding formed interpreter lemmas. -/
theorem tuple_complete {n:Nat}(P:Args n→Prop)(H:TupleNP P):FormedNP P := by
  obtain ⟨k,tm,p,⟨q,hq⟩,hV⟩:=H
  refine ⟨⟨certBound p,ordinaryTest tm p q,?_⟩⟩
  intro x
  have htuple:=raw_tuple_same x
  have hVx: P x ↔ ∃ cert:BitString,cert.length≤Polynomial.eval p (rawTuple x).length ∧ accepts tm (encodeSD (rawTuple x) cert) := by
    rw [htuple]
    exact (tupleLang_exact P x).symm.trans (hV _)
  constructor
  · intro hp
    obtain ⟨s,hs,hacc⟩:=hVx.mp hp
    refine ⟨markNum s,?_,?_⟩
    · rw [certBound_exact]
      have hh:markNum s<2^(markNum s).size:=Nat.size_le.mp (Nat.le_refl _)
      rw [markSize] at hh
      exact hh.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [ordinaryTest_sem]
      refine ⟨Nat.ne_of_gt (markPos s),?_,?_⟩
      · rw [markSize,certClock_exact]
        omega
      · rw [runFinal_exact,num_exact,stateNum_accept]
        exact (accepts_final tm _ _ (hq _)).mp hacc
  · rintro ⟨w,hw,h⟩
    rw [ordinaryTest_sem] at h
    obtain ⟨s,rfl⟩:=wordMark_of_pos w (Nat.pos_of_ne_zero h.1)
    apply hVx.mpr
    refine ⟨s,?_,?_⟩
    · rw [markSize,certClock_exact] at h
      omega
    · have hh:=h.2.2
      rw [runFinal_exact,num_exact,stateNum_accept] at hh
      exact (accepts_final tm _ _ (hq _)).mpr hh

#print axioms tuple_complete
end ATG.C2438
