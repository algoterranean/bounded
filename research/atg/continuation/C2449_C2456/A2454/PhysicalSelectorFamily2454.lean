import FormedStrictCook2454
import QueryPhysical
import NativePhysicalCNF2455
import InitSemantic2453
import LocalSelectors2453
namespace ATG.PaperII.PhysicalSelectorFamily2454
open ATG.PaperII.FormedStrictCook2454 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.PaperII.TMLocal2445 ATG.PaperII.LocalTableau2445
open ATG.PaperII.InitSelector2453 ATG.PhysicalRun2455
open G2452 G2444 PNP.TM PNP.Complexity PNP.Strings
open ATG.BinaryPVCNCompiler (boolNum boolNum_true boolNum_false)
open PaperI.Native
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1500000

def dClock {n:Nat}(width:Polynomial):Term n:=certClock width
def inputClock {n:Nat}(width:Polynomial):Term n:=
  addClock (addClock (mulClock (cClock 2) (wordClock (tupleMark n))) (cClock 2)) (dClock width)
def tClock {n:Nat}(width time:Polynomial):Term n:=polyClock time (inputClock width)
def BClock {n:Nat}(width time:Polynomial):Term n:=
  addClock (addClock (inputClock width) (tClock width time)) one
def fClock {n:Nat}(k:Nat)(width time:Polynomial):Term n:=
  addClock (cClock (k+6)) (mulClock (cClock 8) (BClock width time))

theorem dClock_exact {n:Nat}(width:Polynomial)(x:Args n):
    (evalTerm (dClock width) x).size=width.eval (rawTuple x).length:=
  certClock_exact width x
theorem inputClock_exact {n:Nat}(width:Polynomial)(x:Args n):
    (evalTerm (inputClock width) x).size=inputLength (rawTuple x) (width.eval (rawTuple x).length) := by
  rw [inputClock,addClock_exact,addClock_exact,mulClock_exact,cClock_exact,
    dClock_exact,wordClock_exact _ _ _ (tupleMark_exact x)]
  rfl
theorem tClock_exact {n:Nat}(width time:Polynomial)(x:Args n):
    (evalTerm (tClock width time) x).size=physicalTime time (rawTuple x) (width.eval (rawTuple x).length) := by
  rw [tClock,polyClock_exact,inputClock_exact]
  rfl
theorem BClock_exact {n:Nat}(width time:Polynomial)(x:Args n):
    (evalTerm (BClock width time) x).size=physicalB time (rawTuple x) (width.eval (rawTuple x).length) := by
  rw [BClock,addClock_exact,addClock_exact,inputClock_exact,tClock_exact]
  change inputLength _ _+physicalTime _ _ _+Nat.size 1=_
  rw [Nat.size_one]
  rfl
theorem fClock_exact {n:Nat}(k:Nat)(width time:Polynomial)(x:Args n):
    (evalTerm (fClock k width time) x).size=fieldCount k (physicalB time (rawTuple x) (width.eval (rawTuple x).length)) := by
  rw [fClock,addClock_exact,cClock_exact,mulClock_exact,cClock_exact,BClock_exact]
  rfl

/-- Transport a program between definitionally identical finite
    dimensions established by the actual formed clocks. -/
def castProgram {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k):LocalProgram d' F' k := by
  subst d';subst F';exact P

theorem cast_initPort {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k)(j:Fin F'):
    ((castProgram hd hf P).initPort j).val=(P.initPort ⟨j.val,by rw [hf];exact j.isLt⟩).val := by
  subst d';subst F';rfl
theorem cast_initBit {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k)(j:Fin F')(b:Bool):
    (castProgram hd hf P).initBit j b=P.initBit ⟨j.val,by rw [hf];exact j.isLt⟩ b := by
  subst d';subst F';rfl
theorem cast_ports {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k)(j:Fin F')(r:Fin k):
    ((castProgram hd hf P).ports j r).val=(P.ports ⟨j.val,by rw [hf];exact j.isLt⟩ r).val := by
  subst d';subst F';rfl
theorem cast_localBit {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k)(j:Fin F')(b:Fin k→Bool):
    (castProgram hd hf P).localBit j b=P.localBit ⟨j.val,by rw [hf];exact j.isLt⟩ b := by
  subst d';subst F';rfl
theorem cast_accept {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k):
    (castProgram hd hf P).accept.val=P.accept.val := by
  subst d';subst F';rfl
theorem cast_tableau {d F k d' F':Nat}(hd:d=d')(hf:F=F')(P:LocalProgram d F k)(T:Nat):
    tableauCNF (castProgram hd hf P) T=tableauCNF P T := by
  subst d';subst F';rfl

def chosenProgram {n k:Nat}(tm:TM k)(width time:Polynomial)(x:Args n):
    LocalProgram (evalTerm (dClock width) x).size (evalTerm (fClock k width time) x).size (portCount k) :=
  castProgram (dClock_exact width x).symm (fClock_exact k width time x).symm
    (physicalProgram tm time (rawTuple x) (width.eval (rawTuple x).length))

def indexTerm {n:Nat}:Term (n+1):=.var 0
def initPortForm {n:Nat}(k:Nat)(width time:Polynomial):Term (n+1) :=
  initPortTerm k (len (weaken (BClock width time))) (len (weaken (dClock width)))
    (len (wordClock (weaken (tupleMark n)))) indexTerm
def initBitForm {n k:Nat}(tm:TM k)(width time:Polynomial)(b:Bool):Term (n+1):=
  initBitTerm tm time (weaken (tupleMark n)) (weaken (dClock width)) (len (weaken (BClock width time))) indexTerm b

theorem initPortForm_exact {n k:Nat}(tm:TM k)(width time:Polynomial)(x:Args n)
    (j:Fin (evalTerm (fClock k width time) x).size):
    evalTerm (initPortForm k width time) (push j.val x)=((chosenProgram tm width time x).initPort j).val := by
  rw [initPortForm,initPortTerm_exact]
  change initPortNum k (evalTerm (weaken (BClock width time)) (push j.val x)).size
    (evalTerm (weaken (dClock width)) (push j.val x)).size
    (evalTerm (wordClock (weaken (tupleMark n))) (push j.val x)).size j.val=_
  rw [chosenProgram,cast_initPort]
  rw [eval_weaken,eval_weaken,BClock_exact,dClock_exact,
    wordClock_exact _ _ _ ((eval_weaken (tupleMark n) x j.val).trans (tupleMark_exact x))]
  rfl

theorem initBitForm_exact {n k:Nat}(tm:TM k)(width time:Polynomial)(x:Args n)
    (j:Fin (evalTerm (fClock k width time) x).size)(b:Bool):
    decide (evalTerm (initBitForm tm width time b) (push j.val x)≠0)=
      (chosenProgram tm width time x).initBit j b := by
  rw [initBitForm,initBitTerm_exact _ _ _ _ _ _ _ _ _ ((eval_weaken (tupleMark n) x j.val).trans (tupleMark_exact x))]
  change decide (boolNum (rowTruth (evalTerm (weaken (BClock width time)) (push j.val x)).size
    (initConfig tm (encodeSD (rawTuple x)
      (syntheticCert (evalTerm (weaken (dClock width)) (push j.val x)).size
        (initPortNum k (evalTerm (weaken (BClock width time)) (push j.val x)).size
          (evalTerm (weaken (dClock width)) (push j.val x)).size (rawTuple x).length j.val) b))) j.val)≠0)=_
  rw [chosenProgram,cast_initBit]
  rw [eval_weaken,eval_weaken,BClock_exact,dClock_exact]
  unfold physicalProgram program initialBit
  simp only
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro h; by_contra hn; exact h ((boolNum_false _).mpr hn)
  · intro h; rw [(boolNum_true _).mpr h];decide

/-- Remaining input is exactly the local port and local sign selectors.
    Their correctness is independently supplied by L2453. -/
structure LocalSelectors (k:Nat) (tm:TM k) where
  port : ∀ {n:Nat}(B f:Term n)(j:Fin (portCount k)),Term n
  bit : ∀ {n:Nat}(B f:Term n)(b:Fin (portCount k)→Bool),Term n
  port_exact : ∀ {n B:Nat}(B' f':Term n)(x:Args n)(f:Fin (fieldCount k B))
    (hB:0<B)(hB':evalTerm B' x=B)(hf':evalTerm f' x=f.val)(j:Fin (portCount k)),
    evalTerm (port B' f' j) x=(localPort hB f j).val
  bit_exact : ∀ {n B:Nat}(B' f':Term n)(x:Args n)(f:Fin (fieldCount k B))
    (hB':evalTerm B' x=B)(hf':evalTerm f' x=f.val)(b:Fin (portCount k)→Bool),
    evalTerm (bit B' f' b) x=(localBit tm f b).toNat

def actualSelector {n k:Nat}(tm:TM k)(width time:Polynomial)(L:LocalSelectors k tm):
    SelectorFamily n (portCount k) where
  dClock:=dClock width
  fClock:=fClock k width time
  tClock:=tClock width time
  P:=chosenProgram tm width time
  initPort:=initPortForm k width time
  initBit:=initBitForm tm width time
  port:=fun j=>L.port (len (weaken (BClock width time))) indexTerm j
  localBit:=fun b=>L.bit (len (weaken (BClock width time))) indexTerm b
  acceptAddr:=num k
  initPort_exact:=initPortForm_exact tm width time
  initBit_exact:=initBitForm_exact tm width time
  port_exact:=by
    intro x j r
    rw [chosenProgram,cast_ports]
    apply L.port_exact _ _ _ _ (physicalB_pos time (rawTuple x) (width.eval (rawTuple x).length)) _ _ _
    · change (evalTerm (weaken (BClock width time)) (push j.val x)).size=_
      rw [eval_weaken,BClock_exact]
    · rfl
  localBit_exact:=by
    intro x j b
    rw [chosenProgram,cast_localBit]
    let f : Fin (fieldCount k (physicalB time (rawTuple x) (width.eval (rawTuple x).length))) :=
      ⟨j.val, by rw [←fClock_exact k width time x]; exact j.isLt⟩
    rw [L.bit_exact _ _ _ f (by
      change (evalTerm (weaken (BClock width time)) (push j.val x)).size=_
      rw [eval_weaken,BClock_exact]) rfl b]
    change decide ((localBit tm _ b).toNat≠0)=localBit tm _ b
    cases localBit tm _ b <;> decide
  acceptAddr_exact:=by
    intro x
    rw [num_exact,chosenProgram,cast_accept]
    rfl

theorem actual_query_exact {n k:Nat}(tm:TM k)(width time:Polynomial)(L:LocalSelectors k tm)(x:Args n):
    (evalTerm (actualSelector (n:=n) tm width time L).queryTerm x).bits =
       encodeCNF (physicalCNF tm time (rawTuple x) (width.eval (rawTuple x).length)) := by
  rw [(actualSelector (n:=n) tm width time L).query_bits x]
  change encodeCNF (tableauCNF (chosenProgram tm width time x)
    (evalTerm (tClock width time) x).size)=_
  rw [chosenProgram,cast_tableau,tClock_exact]
  rfl

def actualLocalSelectors {k:Nat}(tm:TM k):LocalSelectors k tm where
  port := fun B f j=>ATG.PaperII.LocalSelectors2453.localPortTerm k j.val B f
  bit := fun B f b=>ATG.PaperII.LocalSelectors2453.localBitTerm tm B f b
  port_exact := by
    intro n B B' f' x f hB hB' hf' j
    rw [ATG.PaperII.LocalSelectors2453.localPortTerm_exact,hB',hf']
    rfl
  bit_exact := by
    intro n B B' f' x f hB' hf' b
    exact ATG.PaperII.LocalSelectors2453.localBitTerm_exact tm B' f' x f hB' hf' b

/-- Fixed physical verifier query compiled into a real formed binary
    term, with every field selector provided by checked native code. -/
def physicalQueryTerm {n k:Nat}(tm:TM k)(width time:Polynomial):Term n :=
  (actualSelector tm width time (actualLocalSelectors tm)).queryTerm

theorem physicalQueryTerm_exact {n k:Nat}(tm:TM k)(width time:Polynomial)(x:Args n):
    (evalTerm (physicalQueryTerm tm width time) x).bits=
      encodeCNF (physicalCNF tm time (rawTuple x) (width.eval (rawTuple x).length)) :=
  actual_query_exact tm width time (actualLocalSelectors tm) x

#print axioms physicalQueryTerm_exact
#print axioms dClock_exact
#print axioms fClock_exact
#print axioms initPortForm_exact
#print axioms initBitForm_exact
#print axioms actual_query_exact
end
end ATG.PaperII.PhysicalSelectorFamily2454
