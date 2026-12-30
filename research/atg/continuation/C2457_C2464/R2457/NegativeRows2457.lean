import FixedPack2457
import PaperIIPCMPermitTableFull
import PaperIIPCMFlattenFull
namespace ATG.PaperII.FixedPack2457
open BatchRuntime2443 (produced rowEncode)
open BatchModel (Raw Pack Row negativeRaws)
open PaperI.Native (mark unmark_mark)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open PCMRecordCompose (packFields packFields_rep)
open PCMRecordLocal (eqConst eqConst_rep)
open PCMIndexFull (lookup lookup_encoded)
open PCMPermitTableAlgebra (tableOf tableOf_rep tableOf_exact countOf countOf_rep countOf_exact)
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

-- This is a list frame without its terminal marker: exactly what is
-- concatenated for a stream of dynamically filtered literal raw words.
def frame (F:Raw):Raw:=strip (strip (ConePack.encode [F]))
theorem frame_exact (F:Raw):frame F=List.replicate F.length true++[false]++F:=by
  unfold frame
  have h:ConePack.encode [F]=mark (mark (List.replicate F.length true++[false]++F)):=by
    simp [ConePack.encode,RawParser.pairEncode,mark,List.append_assoc]
  rw [h]
  simp [strip,unmark_mark]

def frameRaw (w:Raw):Raw:=frame (rawAt w)
theorem frameRaw_rep:WRep frameRaw:=by
  have hp : WRep (packFields [rawAt]) := by
    apply packFields_rep
    intro f hf
    have h:f=rawAt:=by simpa using hf
    rw [h]
    exact rawAt_rep
  exact PCMWordCompFull.wordComp strip (fun w=>strip (packFields [rawAt] w)) PCMStrip.strip_rep
    (PCMWordCompFull.wordComp strip (packFields [rawAt]) PCMStrip.strip_rep hp)

def isNegative (w:Raw):Bool:=eqConst [false] (bitAt w)
theorem isNegative_rep:BRep isNegative:=
  PCMBooleanComp.boolComp (eqConst [false]) bitAt (eqConst_rep _) bitAt_rep

def negativeFrame (w:Raw):Raw:=if isNegative w then frameRaw w else []
theorem negativeFrame_rep:WRep negativeFrame:=
  PCMConditionalWord.gate_rep _ _ isNegative_rep frameRaw_rep

def negativeStream (j:Nat)(w:Raw):Raw:=PCMFlattenFull.flatten (tableOf negativeFrame (cap j) (ctx j) w)
theorem negativeStream_rep (j:Nat):WRep (negativeStream j):=
  PCMWordCompFull.wordComp PCMFlattenFull.flatten (tableOf negativeFrame (cap j) (ctx j))
    PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ negativeFrame_rep (cap_rep j) (ctx_rep j))

def negativeCount (j:Nat)(w:Raw):Raw:=countOf isNegative (cap j) (ctx j) w
theorem negativeCount_rep (j:Nat):WRep (negativeCount j):=
  countOf_rep PCMPermitTableFull.table _ _ _ isNegative_rep (cap_rep j) (ctx_rep j)

def negativeWord (j:Nat)(w:Raw):Raw:=mark (negativeStream j w++negativeCount j w)
theorem negativeWord_rep (j:Nat):WRep (negativeWord j):=
  PCMWordCompFull.wordComp mark (fun w=>negativeStream j w++negativeCount j w) PCMMarker.marker_rep
    (ProducerClockFields.append_rep _ _ (negativeStream_rep j) (negativeCount_rep j))

theorem encode_frames (L:List Raw):
    ConePack.encode L=mark ((L.map frame).flatten++List.replicate L.length true):=by
  induction L with
  | nil=>rfl
  | cons F L ih=>
    rw [ConePack.encode,ih]
    simp only [List.map_cons,List.flatten_cons,List.length_cons,frame_exact,RawParser.pairEncode,mark]
    simp [List.append_assoc,List.replicate_succ']

theorem negativeFrame_exact (F:Raw)(p:Pack)(i:Nat)(hi:i<p.rows.length):
    negativeFrame (pairRaw (List.replicate i true) (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))=
      if p.rows[i].bit=false then frame p.rows[i].raw else []:=by
  unfold negativeFrame isNegative frameRaw bitAt rawAt
  rw [addressed_exact _ _ _ hi]
  simp only [rowEncode]
  have h0 : nth 0 (ConePack.encode [p.rows[i].raw,[p.rows[i].bit],p.rows[i].witness]) = p.rows[i].raw := by
    rw [nth_encode];rfl;simp
  have h1 : nth 1 (ConePack.encode [p.rows[i].raw,[p.rows[i].bit],p.rows[i].witness]) = [p.rows[i].bit] := by
    rw [nth_encode];rfl;simp
  rw [h0,h1]
  cases h:p.rows[i].bit <;> simp [eqConst,h]

theorem negativeFrame_end (F:Raw)(p:Pack):
    negativeFrame (pairRaw (List.replicate p.rows.length true) (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))=[]:=by
  unfold negativeFrame isNegative bitAt addressedRow
  rw [left_pair,right_pair,left_pair,lookup_encoded]
  have he: (p.rows.map rowEncode)[p.rows.length]? = none:=by simp
  rw [List.length_replicate,he]
  rfl

theorem filtered_frames (L:List Row):
    (L.map (fun r=>if r.bit=false then frame r.raw else [])).flatten=
      (((L.filter (fun r=> !r.bit)).map Row.raw).map frame).flatten:=by
  induction L with
  | nil=>rfl
  | cons r L ih=>cases h:r.bit <;> simp [h,ih]

theorem negativeStream_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    negativeStream j (input m F)=((negativeRaws p).map frame).flatten:=by
  rw [negativeStream,tableOf_exact,PCMFlattenFull.flatten_encoded,cap_exact _ _ _ _ hp,ctx_exact _ _ _ _ hp]
  rw [List.range_succ,List.map_append,List.flatten_append]
  simp only [List.map_cons,List.map_nil,negativeFrame_end,List.nil_append,List.append_nil,List.flatten_nil]
  have he : (List.range p.rows.length).map (fun i=>negativeFrame
      (pairRaw (List.replicate i true) (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))) =
      p.rows.map (fun r=>if r.bit=false then frame r.raw else []) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_range]
      exact negativeFrame_exact _ _ _ (by simpa using hi)
  rw [he,filtered_frames]
  simp [negativeRaws]

theorem negativeBit_exact (F:Raw)(p:Pack)(i:Nat)(hi:i<p.rows.length):
    isNegative (pairRaw (List.replicate i true) (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))=
      !p.rows[i].bit:=by
  unfold isNegative bitAt
  rw [addressed_exact _ _ _ hi,rowEncode,nth_encode]
  · cases h:p.rows[i].bit <;> rfl
  · simp

theorem negativeCount_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    negativeCount j (input m F)=List.replicate (negativeRaws p).length true:=by
  rw [negativeCount,countOf_exact,cap_exact _ _ _ _ hp,ctx_exact _ _ _ _ hp,List.range_succ]
  have hend:isNegative (pairRaw (List.replicate p.rows.length true)
      (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))=false:=by
    unfold isNegative bitAt addressedRow
    rw [left_pair,right_pair,left_pair,lookup_encoded]
    have he: (p.rows.map rowEncode)[p.rows.length]? = none:=by simp
    rw [List.length_replicate,he]
    rfl
  simp only [List.filter_append,List.length_append,List.filter_cons,hend,List.filter_nil,if_false,List.length_nil,Nat.add_zero]
  let q:=fun i=>isNegative (pairRaw (List.replicate i true)
      (pairRaw (ConePack.encode (p.rows.map rowEncode)) F))
  have he:(List.range p.rows.length).map q=p.rows.map (fun row=> !row.bit):=by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [q,List.getElem_map,List.getElem_range]
      exact negativeBit_exact _ _ _ (by simpa using hi)
  have h1:=congrArg (fun (L:List Bool)=>(L.filter id).length) he
  have hcount:((List.range p.rows.length).filter q).length=(p.rows.filter (fun r=> !r.bit)).length:=by
    simpa [List.filter_map,Function.comp_def,q] using h1
  simpa only [q,negativeRaws,List.length_map] using congrArg (fun n:Nat=>List.replicate n true) hcount

theorem negativeWord_exact (j m:Nat)(F:Raw)(p:Pack)(hp:produced j m=some p):
    negativeWord j (input m F)=ConePack.encode (negativeRaws p):=by
  rw [negativeWord,negativeStream_exact _ _ _ _ hp,negativeCount_exact _ _ _ _ hp,encode_frames]

#print axioms negativeWord_rep
#print axioms negativeWord_exact
#print axioms negativeFrame_end
end ATG.PaperII.FixedPack2457
