import NativePaidBit3590
import OrdinaryDecision2438
namespace G3510
open G3446 ATG.C2438
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVCut
open ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration ATG.BinaryPVSharpSearch1071 ATG.BinaryPVOpenInduction
open ATG.BinaryPVSelect ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.PaperII ATG.PaperII.PCMKernelClosure
open ATG.PaperII.CanonicalRecords (traceWord)
open PaperI.Native PNP.Complexity PNP.TM PNP.Strings
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def constantClock3590 {n:Nat}:Nat→Clock n
 | 0=>.zero
 | k+1=>.plus .one (constantClock3590 k)
theorem constantClock_exact3590 {n:Nat}(k:Nat)(x:Args n):
    clockSize x (constantClock3590 k)=k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>change 1+clockSize x (constantClock3590 k)=k+1;rw [ih,Nat.add_comm]

def physicalClock3590:Clock 4:=
  .plus
    (.plus
      (.times (.plus (.input 0) (constantClock3590 2)) (.input 1))
      (.times (.plus (.input 3) .one)
        (.plus (.plus (.plus (.input 0) (constantClock3590 2))
                      (.plus (.input 2) (constantClock3590 2)))
               (.times (constantClock3590 15) (.plus (.input 3) .one)))))
    .one

def physicalQ3590:Term 3:=substTerm (fun _=>.var 0) qCarrier
def physicalB3590:Term 3:=substTerm (fun _=>.var 0) bCarrier
def physicalN3590:Term 3:=substTerm (fun _=>.var 1) nCarrier
def physicalCap3590:Term 3:=substTerm ![physicalQ3590,physicalB3590,physicalN3590,.var 2] (clockTerm physicalClock3590)

theorem physicalCap_exact3590 (x:Args 3)(C:PaperI.Native.Code)(raw:Bits)
    (hp:parseMarked .decision (x 0).bits=some C)(hf:(x 1).bits=mark raw):
    (evalTerm physicalCap3590 x).size=nativeTraceLen C.q raw.length (x 2).size:=by
  rw [physicalCap3590,eval_subst_std,clock_exact]
  have hq:(evalTerm physicalQ3590 x).size=C.q:=by rw [physicalQ3590,eval_subst_std];exact qCarrier_exact hp
  have hb:(evalTerm physicalB3590 x).size=width C.q:=by rw [physicalB3590,eval_subst_std];exact bCarrier_exact hp
  have hn:(evalTerm physicalN3590 x).size=raw.length:=by rw [physicalN3590,eval_subst_std];exact nCarrier_exact hf
  unfold physicalClock3590
  simp only [clockSize,constantClock_exact3590]
  change ((evalTerm physicalQ3590 x).size+2)*(evalTerm physicalB3590 x).size+
    ((x 2).size+1)*(((evalTerm physicalQ3590 x).size+2)+((evalTerm physicalN3590 x).size+2)+15*((x 2).size+1))+1=_
  rw [hq,hb,hn]
  rfl

-- The current bit index is numeric j. Its unary carrier is carved
-- from the already physically payable exact output cap, never expanded
-- from a short binary index without this bound.
def queryIndex3590:Term 4:=shortCarrier (weaken physicalCap3590) (.var 0)
def queryArgs3590 (x:Args 4):Args 4:=![evalTerm queryIndex3590 x,x 1,x 2,x 3]
def queryTerm3590 {k:Nat}(tm:TM k)(p:Polynomial):Term 4:=
  .app (decisionCode tm p (tupleMark 4)) ![queryIndex3590,.var 1,.var 2,.var 3]

theorem queryIndex_exact3590 (x:Args 3)(j:Nat):
    (evalTerm queryIndex3590 (push j x)).size=min j (evalTerm physicalCap3590 x).size:=by
  rw [queryIndex3590,shortCarrier_exact]
  have he:evalTerm (weaken physicalCap3590) (push j x)=evalTerm physicalCap3590 x:=by
    rw [←standard_value,show push j x=extend j x from rfl,value_weaken,standard_value]
  rw [he];rfl

theorem query_term_exact3590 (g:Word→Word){k:Nat}(tm:TM k)(p:Polynomial)
    (hp:timeComplexity tm p.eval)(hdec:decides tm (fun w=>traceQueryBit3590 g w=true))
    (x:Args 3)(j:Nat)(hcap:j<(evalTerm physicalCap3590 x).size)
    (hout:j<(g (payTuple3582 (x 0) (x 1) (x 2))).length):
    evalTerm (queryTerm3590 tm p) (push j x)=1↔
      rawBit j (g (payTuple3582 (x 0) (x 1) (x 2))):=by
  let J:=evalTerm queryIndex3590 (push j x)
  let X:Args 4:=![J,x 0,x 1,x 2]
  have hJ:J.size=j:=by rw [queryIndex_exact3590,Nat.min_eq_left hcap.le]
  change evalCode (decisionCode tm p (tupleMark 4)) (fun i=>evalTerm (![queryIndex3590,.var 1,.var 2,.var 3] i) (push j x))=1↔_
  have he:(fun i=>evalTerm (![queryIndex3590,.var 1,.var 2,.var 3] i) (push j x))=X:=by
    funext i;fin_cases i <;> rfl
  rw [he,(decisionCode_exact tm p hp (tupleMark 4) X (rawTuple X) (tupleMark_exact X)).2]
  change accepts tm (sdInput3590 J (x 0) (x 1) (x 2))↔_
  rw [(hdec _).2]
  change traceQueryBit3590 g (sdInput3590 J (x 0) (x 1) (x 2))=true ↔ _
  rw [traceQueryBit_exact3590 _ _ _ _ _ (by rw [hJ];exact hout),hJ]

def queryPred3590 {k:Nat}(tm:TM k)(p:Polynomial):Sharp 4:=
  .openF (.eq (queryTerm3590 tm p) one)

theorem query_pred_exact3590 (g:Word→Word){k:Nat}(tm:TM k)(p:Polynomial)
    (hp:timeComplexity tm p.eval)(hdec:decides tm (fun w=>traceQueryBit3590 g w=true))
    (x:Args 3)(j:Nat)(hcap:j<(evalTerm physicalCap3590 x).size)
    (hout:j<(g (payTuple3582 (x 0) (x 1) (x 2))).length):
    standardEval (push j x) (OTest (queryPred3590 tm p))↔
      rawBit j (g (payTuple3582 (x 0) (x 1) (x 2))):=by
  rw [test_standard]
  change Holds standardStructure (push j x) (embedOpen (.eq (queryTerm3590 tm p) one))↔_
  rw [standard_open]
  exact query_term_exact3590 g tm p hp hdec x j hcap hout

def collectedPaid3590 {k:Nat}(tm:TM k)(p:Polynomial):Term 3:=
  collect (queryPred3590 tm p) physicalCap3590
def formedPaid3590 {k:Nat}(tm:TM k)(p:Polynomial):Term 3:=
  chooseT (.var 1) (collectedPaid3590 tm p) z

theorem formedPaid_zero3590 {k:Nat}(tm:TM k)(p:Polynomial)(E T:Nat):
    evalTerm (formedPaid3590 tm p) ![E,0,T]=0:=by
  unfold formedPaid3590
  change evalCode chooseCode (fun j=>evalTerm (![.var 1,collectedPaid3590 tm p,z] j) ![E,0,T])=_
  have he:(fun j=>evalTerm (![.var 1,collectedPaid3590 tm p,z] j) ![E,0,T])=
      ![0,evalTerm (collectedPaid3590 tm p) ![E,0,T],0]:=by
    funext j;fin_cases j<;>rfl
  rw [he,choose_exact]
  rfl

theorem formedPaid_physical3590 (g:Word→Word){k:Nat}(tm:TM k)(p:Polynomial)
    (hp:timeComplexity tm p.eval)(hdec:decides tm (fun w=>traceQueryBit3590 g w=true))
    (x:Args 3)(C:PaperI.Native.Code)(raw:Bits)
    (hE:parseMarked .decision (x 0).bits=some C)(hF:(x 1).bits=mark raw)
    (hg:g (payTuple3582 (x 0) (x 1) (x 2))=ATG.PaperII.CanonicalRecords.traceWord C raw (x 2).size):
    (evalTerm (formedPaid3590 tm p) x).bits=ATG.PaperII.CanonicalRecords.traceWord C raw (x 2).size:=by
  let Z:=ATG.PaperII.CanonicalRecords.traceWord C raw (x 2).size
  have hf:x 1≠0:=(marked_nonzero3574 _).mp ((PaperI.StandardClocked.std_marked_exact _).mpr ⟨raw,hF⟩)
  have hl:Z.length=(evalTerm physicalCap3590 x).size:=by
    rw [physicalCap_exact3590 x C raw hE hF]
    exact canonical_trace_length3582 C raw _ (FairProducer.parsed_legal _ _ hE)
  have he:evalTerm (formedPaid3590 tm p) x=evalTerm (collectedPaid3590 tm p) x:=by
    unfold formedPaid3590
    change evalCode chooseCode (fun j=>evalTerm (![.var 1,collectedPaid3590 tm p,z] j) x)=_
    have hh:(fun j=>evalTerm (![.var 1,collectedPaid3590 tm p,z] j) x)=
        ![x 1,evalTerm (collectedPaid3590 tm p) x,0]:=by
      funext j;fin_cases j<;>rfl
    rw [hh,choose_exact,if_neg hf]
  rw [he]
  apply canon_ext (bits_canon _) (by unfold ATG.PaperII.CanonicalRecords.traceWord packTrace;exact PaperI.AdviceGrant.marked_canon _)
  intro j
  rw [collectedPaid3590,collect_bit_standard]
  by_cases hj:j<Z.length
  · have hjc:j<(evalTerm physicalCap3590 x).size:=by rw [←hl];exact hj
    rw [query_pred_exact3590 g tm p hp hdec x j hjc (by rw [hg];exact hj),hg]
    simp [hjc]
  · have hn:¬rawBit j Z:=fun hb=>hj (rawBit_lt hb)
    have hjc:¬j<(evalTerm physicalCap3590 x).size:=by rw [←hl];exact hj
    exact ⟨fun hh=>(hjc hh.1).elim,fun hh=>(hn hh).elim⟩

-- The actual paid native producer, now specialized through only the
-- small A2438 ordinary machine compiler. No WRepWord2458 import.
theorem actualPaidTraceRep3590:Nonempty PaidTraceRep3582:=by
  obtain ⟨g,hg,hz,hphysical⟩:=actual_paid_native3582
  obtain ⟨k,tm,hdec,⟨p,hp⟩⟩:=traceQuery_inP3590 g hg
  refine ⟨⟨formedPaid3590 tm p,formedPaid_zero3590 tm p,?_⟩⟩
  intro E F T C raw hE hF
  exact formedPaid_physical3590 g tm p hp hdec ![E,F,T] C raw hE hF (hphysical E F T C raw hE hF)

theorem actual_paid_D3590:
    ∃dec:PaidTraceRep3582,∀P:Structure,UOpen P→
      (Holds P Fin.elim0 (PaidDeferredD3582 dec)↔
        Holds P Fin.elim0 ATG.PaperII.BinarySharpSAT1071.BinaryTDec):=by
  obtain ⟨dec⟩:=actualPaidTraceRep3590
  exact ⟨dec,fun _ h=>paid_deferred_equiv3582 h dec⟩

#print axioms physicalCap_exact3590
#print axioms queryIndex_exact3590
#print axioms query_term_exact3590
#print axioms query_pred_exact3590
#print axioms formedPaid_zero3590
#print axioms formedPaid_physical3590
#print axioms actualPaidTraceRep3590
#print axioms actual_paid_D3590
end
end G3510
