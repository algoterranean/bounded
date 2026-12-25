import PaperIIProducerClockFields
/-! The remaining native producer problem is now precisely the fixed-code
full chronological trace emitter. Every other literal certificate field
and the entire demand-dependent member/failure payload are implemented
by genuine native routines. Only marked inputs reach the actual fixed
certificate generators, so no extra malformed-input implementation is
assumed in this reduced obligation. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.ProducerTraceReduction
open PaperI.Native PCMKernelClosure PCMEnum PCMClocked PCMPayload PCMCheckerWord
open ProducerAssembly
open PCMWordCompFull (wordComp)
open ConePack (encode)
open ATG.PaperII.Loader (Legal)

def traceFunction (k:Kind) (C:Code) (d:Nat):Word→Word := fun X=>
  let t:=(X.length+2)^d
  let Z:=makeChain (step k (some C) X) (initial k (some C) t) t
  packTrace k C.q X.length t (rankRows C.q) (Z.map (encodeWire k C.q X.length t))
def FixedTrace : Prop:=∀ k C d,Legal k C→WRep (traceFunction k C d)
def rawCert (k:Kind) (r:Routine):Word→Word:=fun X=>certFunction k r (mark X)
def RawCerts : Prop:=∀ k r,WRep (rawCert k r)

theorem parsed_legal {k:Kind} {E:Word} {C:Code} (h:parseMarked k E=some C):Legal k C:=by
  cases k
  · exact PCMSearchDecode.parsed_legal h
  · exact PCMFullDecode.parsed_legal h

theorem cert_from_trace (h:FixedTrace) : RawCerts := by
  intro k r
  cases he:parseMarked k r.code with
  | none=>
    have hEq:rawCert k r=(fun _=>encodeCert dummy):=by
      funext X;simp [rawCert,certFunction,PCMPayload.produce,he]
    rw [hEq]
    exact ProducerBasic.const_rep _
  | some C=>
    let fs:List (Word→Word):=[
      fun X=>List.replicate ((X.length+2)^r.degree) true,
      fun _=>List.replicate r.degree true,
      traceFunction k C r.degree,
      fun X=>encode (ClockRecord.rectangle (X.length+2) ((X.length+2)^r.degree+1) r.degree)]
    have hfs:∀ f∈fs,WRep f:=by
      intro f hf
      simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl
      · exact ProducerPower.power_rep _
      · exact ProducerBasic.const_rep _
      · exact h _ _ _ (parsed_legal he)
      · exact ProducerClockFields.clockRectangle _
    have hEq:rawCert k r=(fun X=>encode (fs.map (fun f=>f X))):=by
      funext X
      simp only [rawCert,certFunction,PCMPayload.produce,he,unmark_mark,encodeCert,fs,List.map_cons,List.map_nil,traceFunction]
      simp [base,mark]
    rw [hEq]
    exact finite_list_rep fs hfs

theorem memberList_raw (r:Nat) (h:WRep (rawCert .decision (specAt r).1)) :
    WRep (fun x=>encode ((members r 0 ((left x).length+1)).map encodeCert)) := by
  have ht:=PCMTablesNativeFull.table (rawCert .decision (specAt r).1) h
  have hc:=wordComp _ left ht PCMLeft.left_rep
  have he: (fun x=>encode ((members r 0 ((left x).length+1)).map encodeCert))=
      (fun x=>tabulate (rawCert .decision (specAt r).1) (left x)):=by
    funext x
    simp [members,tabulate,rawCert,certFunction,decisionProduce,PCMBatch.unaryInput,List.map_map,Function.comp_def]
  rw [he];exact hc

theorem acceptance_raw (r:Nat) (h:WRep (rawCert .decision (specAt r).2.1)) :
    WRep (fun x=>encodeCert (decisionProduce (specAt r).2.1
      (PCMChecker.queryInput (left x).length (Fword x) (baseword x)))) := by
  let Q:=fun x=>PCMChecker.queryInput (left x).length (Fword x) (baseword x)
  have hq:=wordComp strip Q PCMStrip.strip_rep query_rep
  have hc:=wordComp (rawCert .decision (specAt r).2.1) _ h hq
  have he:∀ x,mark (strip (Q x))=Q x:=by
    intro x
    change mark (strip (RawParser.pairEncode (List.replicate (left x).length true) (RawParser.pairEncode (Fword x) (baseword x))))=_
    unfold Q PCMChecker.queryInput
    rw [←mark_pairRaw]
    simp [strip,unmark_mark]
  simpa [rawCert,certFunction,decisionProduce,he,Q] using hc

theorem failureFunction_raw (j:Nat) (h:WRep (rawCert .search (routineAt j))) :
    WRep (failFunction j):=wordComp (rawCert .search (routineAt j)) mword h mword_rep
theorem failureList_raw (r:Nat) (h:∀ j<r,WRep (rawCert .search (routineAt j))) :
    WRep (fun x=>encode ((failures 0 r (left x).length).map encodeCert)) := by
  let fs:List (Word→Word):=(List.range r).map failFunction
  have hfs:∀ f∈fs,WRep f:=by
    intro f hf
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
    exact failureFunction_raw j (h j (List.mem_range.mp hj))
  have he:(fun x=>encode ((failures 0 r (left x).length).map encodeCert))=
      (fun x=>encode (fs.map (fun f=>f x))):=by
    funext x
    simp [failures,fs,failFunction,unaryMarked,mword,PCMBatch.unaryInput,List.map_map,Function.comp_def]
  rw [he]
  exact finite_list_rep fs hfs

theorem produce_raw (r:Nat) (K:RawCerts):WRep (makeKernel r) := by
  let fs:List (Word→Word):=[
    fun _=>List.replicate r true,
    fun x=>encode ((members r 0 ((left x).length+1)).map encodeCert),
    fun x=>encodeCert (decisionProduce (specAt r).2.1
      (PCMChecker.queryInput (left x).length (Fword x) (baseword x))),
    fun x=>encode ((failures 0 r (left x).length).map encodeCert),
    baseword]
  have hfs:∀ f∈fs,WRep f:=by
    intro f hf'
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf'
    rcases hf' with rfl|rfl|rfl|rfl|rfl
    · exact ProducerBasic.const_rep _
    · exact memberList_raw r (K _ _)
    · exact acceptance_raw r (K _ _)
    · exact failureList_raw r (fun j hj=>K _ _)
    · exact baseword_rep
  have h:=wordComp strip _ PCMStrip.strip_rep (finite_list_rep fs hfs)
  have he:makeKernel r=(fun x=>strip (encode (fs.map (fun f=>f x)))):=by
    funext x
    unfold makeKernel PCMPayload.makeCert PCMPayload.makePayload encodePayload
    rfl
  rw [he]
  exact h

theorem producer_from_trace (h:FixedTrace):∀ r,WRep (makeKernel r):=
  fun r=>produce_raw r (cert_from_trace h)
#print axioms parsed_legal
#print axioms cert_from_trace
#print axioms memberList_raw
#print axioms acceptance_raw
#print axioms failureFunction_raw
#print axioms failureList_raw
#print axioms produce_raw
#print axioms producer_from_trace
end ATG.PaperII.ProducerTraceReduction
