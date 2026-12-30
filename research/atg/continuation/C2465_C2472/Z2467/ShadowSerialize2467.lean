import SearchShadow2463
import PaperIIControllerSearchBuffer
import PaperIIControllerPreCompose1068
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ATG.PaperII.SearchShadow2467
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerWordOps ControllerUnaryDivision
open CanonicalClockNative (U)
open ConePack PCMPermitTableAlgebra PCMRecordHeadStep
open SearchShadow2463
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact value value_rep)
open ControllerSearchBuffer (input ordinal ordinal_rep destBits destBits_rep act act_rep move3 move3_rep oldRow oldRow_exact)
noncomputable section

/-- The shadow row uses the actual old search row at decision ordinal j/27.
No-op writes zero in the append-only stream's current blank cell. -/
def src (C:Code)(j:Nat):Row:=C.rows.getD (j/27) (defaultRow C.q)
theorem source_eq (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    ControllerSearchBuffer.sourceRow C j=src C j:=by
  have hi:j/27<C.rows.length:=by rw [hc.2.1,search_scans]; omega
  simp [ControllerSearchBuffer.sourceRow,src,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem src_mem (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    src C j∈C.rows:=by
  rw [←source_eq C j hc hj]
  exact ControllerSearchBuffer.sourceRow_mem C j hc hj

theorem dest_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    destBits (input C j)=beBits (width C.q) (src C j).dest:=by
  rw [ControllerSearchBuffer.destBits,oldRow_exact C j hc hj,source_eq C j hc hj]
  exact PCMRecordCanonical.dest_nth _ _

theorem act_exact (C:Code)(j k:Nat)(hc:Legal .search C)(hj:j<C.q*972)(hk:k<6):
    act k (input C j)=beBits 2 (a (src C j) k):=by
  rw [ControllerSearchBuffer.act_exact C j k hc hj hk,source_eq C j hc hj]
  rfl

theorem move3_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    move3 (input C j)=beBits 2 (if a (src C j) 5=0 then 1 else 2):=by
  have hNo:ControllerSearchBuffer.noOut (input C j)=true ↔ a (src C j) 5=0:=by
    rw [ControllerSearchBuffer.noOut_exact C j hc hj,source_eq C j hc hj]; rfl
  unfold ControllerSearchBuffer.move3 sel
  by_cases h:a (src C j) 5=0
  · rw [if_pos (hNo.mpr h),if_pos h];rfl
  · rw [if_neg (fun e=>h (hNo.mp e)),if_neg h];rfl

def emitRow:WF:=flattenFields
  [destBits,act 0,act 1,act 5,value 0,value 0,act 2,act 3,act 4,move3,value 1,value 1]
theorem emitRow_rep:WRep emitRow:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact destBits_rep
  exact act_rep 0
  exact act_rep 1
  exact act_rep 5
  exact value_rep 0
  exact value_rep 0
  exact act_rep 2
  exact act_rep 3
  exact act_rep 4
  exact move3_rep
  exact value_rep 1
  exact value_rep 1

theorem emitRow_exact (C:Code)(j:Nat)(hc:Legal .search C)(hj:j<C.q*972):
    emitRow (input C j)=rowBits .decision C.q (shadowRow (src C j)):=by
  rw [emitRow,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,dest_exact C j hc hj,
    act_exact C j 0 hc hj (by decide),act_exact C j 1 hc hj (by decide),
    act_exact C j 2 hc hj (by decide),act_exact C j 3 hc hj (by decide),
    act_exact C j 4 hc hj (by decide),act_exact C j 5 hc hj (by decide),
    move3_exact C j hc hj,value]
  rfl

def body:WF:=fun w=>PCMFlattenFull.flatten (tableOf emitRow ControllerSearchBuffer.rowBound id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten
  (tableOf emitRow ControllerSearchBuffer.rowBound id)
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _
    emitRow_rep ControllerSearchBuffer.rowBound_rep PCMIdentity.identity_rep)
theorem body_exact (C:Code)(hc:Legal .search C):
    body (markedCode .search C)=bodyBits .decision C.q (shadowCode C).rows:=by
  unfold body
  rw [tableOf_exact,ControllerSearchBuffer.rowBound_exact _ hc,PCMFlattenFull.flatten_encoded]
  unfold shadowCode bodyBits blocks
  simp only [List.map_map,id_eq,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact emitRow_exact C j hc (List.mem_range.mp hj)

def serialize:WF:=fun w=>mark (ControllerSearchBuffer.header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark
  (fun w=>ControllerSearchBuffer.header w++body w) PCMMarker.marker_rep
  (ProducerClockFields.append_rep ControllerSearchBuffer.header body ControllerSearchBuffer.header_rep body_rep)
theorem serialize_exact (C:Code)(hc:Legal .search C):
    serialize (markedCode .search C)=markedCode .decision (shadowCode C):=by
  rw [serialize,ControllerSearchBuffer.header,qSearch_exact _ hc,body_exact _ hc]
  unfold markedCode shadowCode
  simp [U,List.append_assoc]

/-- Every actually parser-accepted raw search descriptor is translated
to an actually parser-accepted native decision descriptor, whose code
is exactly the certified semantic shadow. -/
theorem serialize_parse {E:Word}{C:Code}(h:parseMarked .search E=some C):
    parseMarked .decision (serialize E)=some (shadowCode C):=by
  have hc:=PCMSearchDecode.parsed_legal h
  have he:E=markedCode .search C:=ControllerPreCompose1068.parsed_exact _ _ _ h
  rw [he,serialize_exact C hc]
  exact Loader.serialize_exact .decision (shadowCode C) (shadowCode_legal C hc)

#print axioms source_eq
#print axioms src_mem
#print axioms dest_exact
#print axioms act_exact
#print axioms move3_exact
#print axioms emitRow_rep
#print axioms emitRow_exact
#print axioms body_rep
#print axioms body_exact
#print axioms serialize_rep
#print axioms serialize_exact
#print axioms serialize_parse
end
end ATG.PaperII.SearchShadow2467
