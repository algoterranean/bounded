import PaperIIPCMTracePackedSlices
import PaperIIPCMRecordOutputShape
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMTraceOutputSlice
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordSlices PCMTraceDims
open PCMRecordHeadStep PCMRecordLocal PCMRecordOutputShape

/-- Search wire output is the last two actual width-(T+1) fields.
Every preceding physical field has a literal runtime width. -/
def outStart : Word→Word :=addWord (addWord qPlus nPlus)
    (mulWord (fun _=>List.replicate (3*tapes .search) true) tPlus)
theorem outStart_rep:WRep outStart :=
  addWord_rep _ _ (addWord_rep _ _ qPlus_rep nPlus_rep)
    (mulWord_rep _ _ (ProducerBasic.const_rep _) tPlus_rep)

def suffixRaw : Word→Word:=dropBy outStart (rowRaw .search)
theorem suffixRaw_rep:WRep suffixRaw :=dropBy_rep _ _ outStart_rep (rowRaw_rep .search)
def lengthField : Word→Word :=takeBy tPlus suffixRaw
def bitsField : Word→Word :=dropBy tPlus suffixRaw
theorem lengthField_rep:WRep lengthField :=takeBy_rep _ _ tPlus_rep suffixRaw_rep
theorem bitsField_rep:WRep bitsField :=dropBy_rep _ _ tPlus_rep suffixRaw_rep

def outputFields : Word→Word:=packFields [lengthField,bitsField]
theorem outputFields_rep : WRep outputFields :=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact lengthField_rep
  · exact bitsField_rep

def outputInput (w:Word):Word:=pairRaw (tPlus w) (outputFields w)
theorem outputInput_rep:WRep outputInput:=PCMPairFull.pair _ _ tPlus_rep outputFields_rep

def payload (w:Word):Word:=outPayload (outputInput w)
theorem payload_rep : WRep payload:=PCMWordCompFull.wordComp outPayload outputInput outPayload_rep outputInput_rep

def shape (w:Word):Bool:=outputShape (outputInput w)
theorem shape_rep : BRep shape:=PCMBooleanComp.boolComp outputShape outputInput outputShape_rep outputInput_rep

def outPrefix (q n T:Nat) (z:WireRow):Word :=
  (bitsCodec (q+2)).encode z.state ++
  (bitsCodec (n+2)).encode z.inputHead ++
  (listCodec (bitsCodec (T+1)) (tapes .search)).encode z.workHeads ++
  (listCodec (listCodec (bitsCodec 2) (T+1)) (tapes .search)).encode z.workCells

theorem wire_concat (q n T:Nat) (z:WireRow):
    (wireCodec .search q n T).encode z=outPrefix q n T z++z.outLength++z.outBits :=by
  simp [wireCodec,isoCodec,tupleCodec,pairCodec,bitsCodec,wireTuple,outPrefix,List.append_assoc]

theorem outPrefix_length (q n T:Nat) (z:WireRow)
    (hg:(wireCodec .search q n T).good z):
    (outPrefix q n T z).length=q+2+(n+2)+(3*tapes .search)*(T+1) :=by
  change (tupleCodec .search q n T).good (wireTuple z) at hg
  simp only [tupleCodec,pairCodec,wireTuple] at hg
  obtain ⟨hs,hi,hh,hc,_,_⟩:=hg
  unfold outPrefix
  simp only [List.length_append]
  rw [(bitsCodec (q+2)).encode_size _ hs,(bitsCodec (n+2)).encode_size _ hi,
    (listCodec (bitsCodec (T+1)) (tapes .search)).encode_size _ hh,
    (listCodec (listCodec (bitsCodec 2) (T+1)) (tapes .search)).encode_size _ hc]
  simp [listCodec_size,bitsCodec,tapes]
  omega

theorem outStart_length (q:Nat) (F:Word) (T:Nat) (w:Word) (i:Nat):
    (outStart (data q F T w i)).length=q+2+(F.length+2)+(3*tapes .search)*(T+1) :=by
  let d:=data q F T w i
  have hq:nth 0 d=List.replicate q true:=nth_encode _ _ (by simp)
  have hF:nth 1 d=F:=nth_encode _ _ (by simp)
  have hT:nth 2 d=List.replicate T true:=nth_encode _ _ (by simp)
  change (outStart d).length=_
  rw [outStart,addWord_len,addWord_len,mulWord_len]
  simp [qPlus,nPlus,tPlus,hq,hF,hT]

theorem suffix_exact (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace .search q F.length T w=some (R,Z)) (hi:i≤T):
    let z:=Z.getD i (encodeWire .search q F.length T (initial .search none T))
    suffixRaw (data q F T w i)=z.outLength++z.outBits :=by
  dsimp only
  let d:=data q F T w i
  let z:=Z.getD i (encodeWire .search q F.length T (initial .search none T))
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hz:Z.length=T+1:=((listCodec_good _ _ _).mp hg.2).1
  have hzmem:z∈Z:=PaperI.Native.getD_mem (xs:=Z) (i:=i) (by omega)
  have hzg:(wireCodec .search q F.length T).good z:=((listCodec_good _ _ _).mp hg.2).2 z hzmem
  have hraw:rowRaw .search d=(wireCodec .search q F.length T).encode z:=(unpacked_slices .search q F T i w R Z h hi).2
  have hl:(outStart d).length=(outPrefix q F.length T z).length:=
    (outStart_length q F T w i).trans (outPrefix_length _ _ _ _ hzg).symm
  change suffixRaw d=z.outLength++z.outBits
  rw [suffixRaw,dropBy_exact _ _ _ (by rw [hl,hraw,wire_concat];simp),hl,hraw,wire_concat, List.append_assoc]
  simp

theorem fields_exact (q:Nat) (F:Word) (T i:Nat) (w:Word) (R:List Word) (Z:List WireRow)
    (h:unpackTrace .search q F.length T w=some (R,Z)) (hi:i≤T):
    let d:=data q F T w i
    let z:=Z.getD i (encodeWire .search q F.length T (initial .search none T))
    lengthField d=z.outLength ∧ bitsField d=z.outBits ∧
      outputInput d=pairRaw (List.replicate (T+1) true) (ConePack.encode [z.outLength,z.outBits]) :=by
  dsimp only
  let d:=data q F T w i
  let z:=Z.getD i (encodeWire .search q F.length T (initial .search none T))
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hz:Z.length=T+1:=((listCodec_good _ _ _).mp hg.2).1
  have hzmem:z∈Z:=PaperI.Native.getD_mem (xs:=Z) (i:=i) (by omega)
  have hzg:(wireCodec .search q F.length T).good z:=((listCodec_good _ _ _).mp hg.2).2 z hzmem
  have hsuf:suffixRaw d=z.outLength++z.outBits:=suffix_exact q F T i w R Z h hi
  obtain ⟨_,_,_,_,_,_,hL,hB⟩:=(wireCodec_good .search q F.length T z).mp hzg
  have hL':z.outLength.length=T+1:=by simpa [outWidth] using hL
  have hB':z.outBits.length=T+1:=by simpa [outWidth] using hB
  have hT:nth 2 d=List.replicate T true:=nth_encode _ _ (by simp)
  have htp:tPlus d=List.replicate (T+1) true:=by simp [tPlus,hT,List.replicate_add]
  have htlen:(tPlus d).length=z.outLength.length:=by rw [htp,List.length_replicate,hL']
  have hroom:(tPlus d).length≤(suffixRaw d).length:=by rw [htlen,hsuf];simp
  have hlen: lengthField d=z.outLength:=by rw [lengthField,takeBy_exact _ _ _ hroom,hsuf,htlen];simp
  have hb: bitsField d=z.outBits:=by rw [bitsField,dropBy_exact _ _ _ hroom,hsuf,htlen];simp
  change lengthField d=z.outLength ∧ bitsField d=z.outBits ∧ _
  refine ⟨hlen,hb,?_⟩
  change outputInput d=_
  simp only [outputInput,outputFields,packFields,List.map_cons,List.map_nil,htp,hlen,hb]
  rfl

#print axioms wire_concat
#print axioms outPrefix_length
#print axioms suffix_exact
#print axioms fields_exact
#print axioms payload_rep
#print axioms shape_rep
end ATG.PaperII.PCMTraceOutputSlice
