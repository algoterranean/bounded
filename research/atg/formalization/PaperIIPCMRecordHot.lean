import PaperIIPCMRecordFields
import PaperIIProducerClockFields
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordHot
open PaperI.Native PCMKernelClosure
open PCMSearchTwin
open PCMClockSplice (zeroTape zero_good read_good)
open PCMCutoff (iter iter_add)
open PCMSearchPhase (run)
open PCMNormalizeSearch (TotalRaw)

/-! Actual variable-length one-hot field validator for supplied literal
trace rows (state, input/work head, output length, clock rows).
A native one-pass bit observer emits exactly the zero-run preceding the
first true or exactly one zero for each following data bit. Comparing
the resulting canonical one-hot word to the original rejects every
malformed all-zero or multiple-one field. The two word functions work
on arbitrary input lengths, not fixed rank fixtures. -/
def bits (after seen : Bool) : Word→Word
  | []=>[]
  | b::w=>
    if seen then if after then false::bits after true w else bits after true w
    else if b then bits after true w
    else if after then bits after false w else false::bits after false w

def tag (seen : Bool) : Nat := if seen then 1 else 0
def next (s a : Nat) : Nat := if s=1 ∨ a=2 then 1 else 0
def outBit (after : Bool) (s a : Nat) : Nat :=
  if a=0 then 0 else if s=1 then (if after then 1 else 0)
  else if a=2 then 0 else if after then 0 else 1

def spec (after : Bool) : Spec where
  q:=2
  action s a w v:=if a=3 then ⟨2,1,w,1,v,1,2⟩ else
    ⟨next s a,2,w,1,v,1,outBit after s a⟩
  pos:=by decide
  legal:=by
    intro s a w v hs ha hw hv
    split
    · simp [hw,hv]
    · cases after <;> simp [hw,hv,next,outBit] <;> split <;> split <;> simp_all <;> split <;> simp_all

theorem start (after : Bool) (F : Word) (T : Nat) :
    step .search (some (code (spec after))) F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) [])=
      cfg T 0 1 0 0 (zeroTape T) (zeroTape T) [] := by
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change 0<2;decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
  simp [spec,next,outBit,inputSymbol,moveInput,moveHead,appendAction]

theorem stepData (after seen b : Bool) (pre rest : Word) (T : Nat) (out : Word) :
    step .search (some (code (spec after))) (pre++b::rest)
      (cfg T (tag seen) (pre.length+1) 0 0 (zeroTape T) (zeroTape T) out)=
      cfg T (tag (seen||b)) (pre.length+2) 0 0 (zeroTape T) (zeroTape T)
        (out++(if (seen && after)||(!seen && !b && !after) then [false] else [])) := by
  have hs:tag seen<(spec after).q:=by change tag seen<2;cases seen <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)),
    PaperI.NativeSATToken.inputSymbol_data]
  have hh:pre.length+2≤(pre++b::rest).length+1:=by simp
  cases after <;> cases seen <;> cases b <;>
    simp [spec,tag,next,outBit,bitNat,moveInput,moveHead,appendAction,Nat.min_eq_right hh]

theorem bits_step (after seen b : Bool) (w : Word) :
    bits after seen (b::w)=(if (seen&&after)||(!seen&&!b&&!after) then [false] else [])++bits after (seen||b) w := by
  cases after <;> cases seen <;> cases b <;> rfl

theorem scan (after seen : Bool) (pre w : Word) (T : Nat) (out : Word) :
    run (spec after) (pre++w) (cfg T (tag seen) (pre.length+1) 0 0 (zeroTape T) (zeroTape T) out) (w.length+1)=
      cfg T 2 ((pre++w).length+1) 0 0 (zeroTape T) (zeroTape T) (out++mark (bits after seen w)) := by
  induction w generalizing pre seen out with
  | nil=>
    simp only [List.append_nil,List.length_nil,Nat.zero_add]
    change step .search (some (code (spec after))) pre (cfg T (tag seen) (pre.length+1) 0 0 (zeroTape T) (zeroTape T) out)=_
    have hs:tag seen<(spec after).q:=by change tag seen<2;cases seen <;> decide
    rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
    simp [bits,spec,inputSymbol,moveInput,moveHead,appendAction,mark]
  | cons b w ih=>
    rw [show (b::w).length+1=1+(w.length+1) by simp;omega]
    unfold run
    rw [iter_add]
    change iter _ (step .search (some (code (spec after))) (pre++b::w)
      (cfg T (tag seen) (pre.length+1) 0 0 (zeroTape T) (zeroTape T) out)) (w.length+1)=_
    rw [stepData]
    have hh:=ih (seen||b) (pre++[b]) (out++(if (seen&&after)||(!seen&&!b&&!after) then [false] else []))
    unfold run at hh
    rw [show pre++[b]++w=pre++b::w by simp,
      show (pre++[b]).length+1=pre.length+2 by simp] at hh
    rw [hh,bits_step]
    simp [mark,List.append_assoc]

theorem bits_rep (after : Bool) : WRep (bits after false) := by
  apply PCMTotalSerial.to_WRep
  refine ⟨spec after,1,by decide,?_⟩
  intro F T hT
  have hs:run (spec after) F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) 1=
      cfg T 0 1 0 0 (zeroTape T) (zeroTape T) []:=by simpa [run,iter] using start after F T
  have hscan:=scan after false [] F T []
  simp only [List.nil_append,List.length_nil,Nat.zero_add,tag,if_false,Bool.false_eq_true] at hscan
  have hr:run (spec after) F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (F.length+2)=
      cfg T 2 (F.length+1) 0 0 (zeroTape T) (zeroTape T) (mark (bits after false F)):=by
    unfold run
    rw [show F.length+2=1+(F.length+1) by omega,iter_add]
    change run (spec after) F (run (spec after) F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) 1) (F.length+1)=_
    rw [hs,hscan]
  exact ⟨F.length+2,by simp,by change (run (spec after) F _ _).state=2;rw [hr];rfl,
    by change (run (spec after) F _ _).output=_;rw [hr];rfl⟩

theorem bits_seen (w : Word) :
    bits false true w=[] ∧ bits true true w=List.replicate w.length false := by
  induction w with
  | nil=>decide
  | cons b w ih=>simp [bits,ih,List.replicate_succ]

theorem bits_prefix (w : Word) : bits false false w=List.replicate (w.findIdx id) false := by
  induction w with
  | nil=>rfl
  | cons b w ih=>
    cases b
    · simp [bits,List.findIdx_cons,ih,List.replicate_succ]
    · simp [bits,List.findIdx_cons,(bits_seen w).1]

theorem bits_suffix (w : Word) : bits true false w=List.replicate (w.length-w.findIdx id-1) false := by
  induction w with
  | nil=>rfl
  | cons b w ih=>
    cases b
    · simp [bits,List.findIdx_cons,ih]
    · simp [bits,List.findIdx_cons,(bits_seen w).2]

def canonical (w : Word):Word:=bits false false w++[true]++bits true false w
def hotShape (w : Word):Bool:=canonical w==w

theorem canonical_rep : WRep canonical := by
  have h0:=ProducerClockFields.append_rep _ _ (bits_rep false) (ProducerBasic.const_rep [true])
  exact ProducerClockFields.append_rep _ _ h0 (bits_rep true)

theorem hotShape_rep : BRep hotShape := by
  have h:=PCMPairFull.pair canonical id canonical_rep PCMIdentity.identity_rep
  simpa [hotShape,eqPair,left_pair,right_pair] using PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep h

theorem hotShape_exact (w : Word) :
    hotShape w=true ↔ (decodeHot w.length w).isSome=true := by
  let i:=w.findIdx id
  have hi:i≤w.length:=List.findIdx_le_length
  by_cases h:i<w.length
  · have he:canonical w=oneHot w.length i:=by
      unfold canonical
      rw [bits_prefix,bits_suffix]
      have hn:0<w.length:=by omega
      have hclock:oneHot w.length i=ClockRecord.oneHot (w.length-1) i:=by
        unfold oneHot ClockRecord.oneHot
        rw [show w.length-1+1=w.length by omega]
        congr 1
      rw [hclock,ProducerClockFields.oneHot_split _ _ (by omega)]
      rw [show w.length-i-1=w.length-1-i by omega]
    simp only [hotShape,he,beq_iff_eq,decodeHot]
    change oneHot w.length i=w ↔ (if i<w.length && w==oneHot w.length i then some i else none).isSome=true
    simp [h,eq_comm (a:=oneHot w.length i)]
  · have hi':i=w.length:=by omega
    have hlen:(canonical w).length=w.length+1:=by
      unfold canonical
      rw [bits_prefix,bits_suffix]
      change (List.replicate i false++[true]++List.replicate (w.length-i-1) false).length=_
      simp [hi']
    have hn:canonical w≠w:=by intro e;rw [e] at hlen;omega
    simp [hotShape,hn,decodeHot,show ¬w.findIdx id<w.length from h]

/-- Actual unary index extraction, with trace one-hot validity checked
separately. -/
theorem hotIndex_rep : WRep (fun w=>List.replicate (w.findIdx id) true) := by
  have h:=PCMWordCompFull.wordComp _ _ ProducerBasic.unary_rep (bits_rep false)
  simpa [bits_prefix] using h

#print axioms bits_rep
#print axioms hotShape_rep
#print axioms hotShape_exact
#print axioms hotIndex_rep
end ATG.PaperII.PCMRecordHot
