import PaperIIControllerWordOps
import PaperIIControllerStripEmit
import PaperIIPCMRawFrameSeedPath

/-! Literal prefix emission is the only variable fragment in the
actual R query loader. We serialize its genuine five-work table from
the supplied raw prefix, using bounded row ordinal and actual bit. -/
set_option maxHeartbeats 650000
namespace ATG.PaperII.ControllerLiteralFrame1067
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull PCMRecordHeadStep PCMTraceDims ConePack Loader
open ControllerWordOps ControllerUnaryDivision PCMPermitTableAlgebra
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact)
open CanonicalClockNative (U)

def inp (w:Word)(i:Nat):Word:=pairRaw (U i) w
def phase:WF:=div 972 left
def q:WF:=plus (unaryOf right) (num 1)
def l:WF:=unaryOf right
theorem phase_rep:WRep phase:=div_rep _ _ PCMLeft.left_rep
theorem q_rep:WRep q:=plus_rep _ _ (unaryOf_rep _ PCMRight.right_rep) (num_rep _)
theorem l_rep:WRep l:=unaryOf_rep _ PCMRight.right_rep
def a:WF:=div 81 (mod 243 left)
def b:WF:=div 27 (mod 81 left)
def c:WF:=div 9 (mod 27 left)
def d:WF:=div 3 (mod 9 left)
def e:WF:=mod 3 left
theorem a_rep:WRep a:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
theorem b_rep:WRep b:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
theorem c_rep:WRep c:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
theorem d_rep:WRep d:=div_rep _ _ (mod_rep _ _ PCMLeft.left_rep)
theorem e_rep:WRep e:=mod_rep _ _ PCMLeft.left_rep

def isWrite:Word→Bool:=lt phase l
theorem isWrite_rep:BRep isWrite:=lt_rep _ _ phase_rep l_rep
def bit (w:Word):Bool:=SourceNativeBounded.bitAt (pairRaw (phase w) (right w))
theorem bit_rep:BRep bit:=PCMBooleanComp.boolComp SourceNativeBounded.bitAt _
  SourceNativeBounded.bitAt_rep (PCMPairFull.pair _ _ phase_rep PCMRight.right_rep)
def tritW:WF:=sel bit (num 2) (num 1)
theorem tritW_rep:WRep tritW:=sel_rep _ _ _ bit_rep (num_rep _) (num_rep _)
def write3:WF:=sel isWrite tritW c
theorem write3_rep:WRep write3:=sel_rep _ _ _ isWrite_rep tritW_rep c_rep
def advance:WF:=sel isWrite (num 2) (num 1)
theorem advance_rep:WRep advance:=sel_rep _ _ _ isWrite_rep (num_rep _) (num_rep _)
def dest:WF:=plus phase (num 1)
theorem dest_rep:WRep dest:=plus_rep _ _ phase_rep (num_rep _)
def destBits:WF:=binary dest (widthOf q)
theorem destBits_rep:WRep destBits:=binary_rep _ _ dest_rep (widthOf_rep _ q_rep)
def trim (f:WF):WF:=binary f (num 2)
theorem trim_rep (f:WF)(hf:WRep f):WRep (trim f):=binary_rep _ _ hf (num_rep _)
def actFields:List WF:=[a,b,write3,d,e,num 1,num 1,num 1,advance,advance,num 1]
theorem actFields_rep:∀ f∈actFields,WRep f:=by
  intro f hf
  simp only [actFields,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact a_rep
  · exact b_rep
  · exact write3_rep
  · exact d_rep
  · exact e_rep
  · exact num_rep _
  · exact num_rep _
  · exact num_rep _
  · exact advance_rep
  · exact advance_rep
  · exact num_rep _
def actBits:WF:=flattenFields (actFields.map trim)
theorem actBits_rep:WRep actBits:=by
  apply flattenFields_rep
  intro f hf
  obtain ⟨g,hg,rfl⟩:=List.mem_map.mp hf
  exact trim_rep g (actFields_rep g hg)
def row:WF:=plus destBits actBits
theorem row_rep:WRep row:=plus_rep _ _ destBits_rep actBits_rep

theorem phase_exact (w:Word)(i:Nat):phase (inp w i)=U (i/972):=by
  rw [phase,div,inp,left_pair,divConst_exact _ _ (by decide)]
  simp [U]
theorem q_exact (w:Word)(i:Nat):q (inp w i)=U (w.length+1):=by
  apply plus_U _ _
  · rw [unaryOf,inp,right_pair];rfl
  · rfl
theorem l_exact (w:Word)(i:Nat):l (inp w i)=U w.length:=by rw [l,unaryOf,inp,right_pair];rfl
theorem a_exact (w:Word)(i:Nat):a (inp w i)=U (i%243/81):=by
  rw [a,div,mod,inp,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem b_exact (w:Word)(i:Nat):b (inp w i)=U (i%81/27):=by
  rw [b,div,mod,inp,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem c_exact (w:Word)(i:Nat):c (inp w i)=U (i%27/9):=by
  rw [c,div,mod,inp,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem d_exact (w:Word)(i:Nat):d (inp w i)=U (i%9/3):=by
  rw [d,div,mod,inp,left_pair,modConst_exact _ _ (by decide),divConst_exact _ _ (by decide)]
  simp [U]
theorem e_exact (w:Word)(i:Nat):e (inp w i)=U (i%3):=by
  rw [e,mod,inp,left_pair,modConst_exact _ _ (by decide)]
  simp [U]
theorem writeTest_exact (w:Word)(i:Nat):isWrite (inp w i)=true↔i/972<w.length:=by
  rw [isWrite,lt,PCMNativeUnpair1065.less_exact,phase_exact,l_exact]
  simp [U]
theorem bit_exact (w:Word)(i:Nat):bit (inp w i)=w.getD (i/972) false:=by
  rw [bit,phase_exact,show right (inp w i)=w from right_pair _ _]
  exact SourceNativeBounded.bitAt_exact _ _
theorem tritW_exact (w:Word)(i:Nat):tritW (inp w i)=U (trit (w.getD (i/972) false)):=by
  rw [tritW,sel,bit_exact]
  cases h:w.getD (i/972) false <;> rfl
theorem write3_exact (w:Word)(i:Nat):
    write3 (inp w i)=U (if i/972<w.length then trit (w.getD (i/972) false) else i%27/9):=by
  unfold write3 sel
  by_cases h:i/972<w.length
  · rw [if_pos ((writeTest_exact _ _).mpr h),if_pos h,tritW_exact]
  · rw [if_neg (fun he=>h ((writeTest_exact _ _).mp he)),if_neg h,c_exact]
theorem advance_exact (w:Word)(i:Nat):
    advance (inp w i)=U (if i/972<w.length then 2 else 1):=by
  unfold advance sel
  by_cases h:i/972<w.length
  · rw [if_pos ((writeTest_exact _ _).mpr h),if_pos h];rfl
  · rw [if_neg (fun he=>h ((writeTest_exact _ _).mp he)),if_neg h];rfl

theorem destBits_exact (w:Word)(i:Nat)(hi:i<(w.length+1)*972):
    destBits (inp w i)=beBits (width (w.length+1)) (i/972+1):=by
  have hd:dest (inp w i)=U (i/972+1):=plus_U _ _ _ _ _ (phase_exact _ _) rfl
  have hw:(widthOf q (inp w i)).length=width (w.length+1):=by
    rw [widthOf_len,q_exact];simp [U]
  have hb:(dest (inp w i)).length<2^(widthOf q (inp w i)).length:=by
    rw [hd,hw]
    simp only [U,List.length_replicate]
    exact (show i/972+1≤w.length+2 by omega).trans_lt (width_bound _)
  rw [destBits,binary_exact _ _ _ hb,hw,hd]
  simp [U]

theorem actBits_exact (w:Word)(i:Nat):
    actBits (inp w i)=blocks (beBits 2) [i%243/81,i%81/27,
      if i/972<w.length then trit (w.getD (i/972) false) else i%27/9,
      i%9/3,i%3,1,1,1,if i/972<w.length then 2 else 1,if i/972<w.length then 2 else 1,1]:=by
  unfold actBits
  rw [flattenFields_exact]
  unfold blocks
  simp only [List.map_map]
  have hmap:(actFields.map fun f=>(f (inp w i)).length)=
      [i%243/81,i%81/27,if i/972<w.length then trit (w.getD (i/972) false) else i%27/9,
        i%9/3,i%3,1,1,1,if i/972<w.length then 2 else 1,if i/972<w.length then 2 else 1,1]:=by
    simp [actFields,a_exact,b_exact,write3_exact,d_exact,e_exact,advance_exact,num,U]
  have hlt:∀ f∈actFields,(f (inp w i)).length<4:=by
    intro f hf
    have hf':(f (inp w i)).length∈actFields.map (fun g=>(g (inp w i)).length):=List.mem_map.mpr ⟨f,hf,rfl⟩
    rw [hmap] at hf'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf'
    have ht:trit (w.getD (i/972) false)<4:=by
      cases w.getD (i/972) false <;> decide
    rcases hf' with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> try omega
    all_goals split <;> omega
  apply congrArg List.flatten
  rw [←hmap,List.map_map]
  apply List.map_congr_left
  intro f hf
  change trim f (inp w i)=beBits 2 (f (inp w i)).length
  have ht:(f (inp w i)).length<2^(num 2 (inp w i)).length:=by
    simpa [num,U] using hlt f hf
  simpa [trim,num,U] using binary_exact f (num 2) (inp w i) ht

theorem row_exact (w:Word)(i:Nat)(hi:i<(w.length+1)*972):
    row (inp w i)=rowBits .decision (PCMRawFrameLiteral.spec w).q
      (PCMDecisionFull.row (PCMRawFrameLiteral.spec w) (i/972) (i%972/243)
        (i%243/81) (i%81/27) (i%27/9) (i%9/3) (i%3)):=by
  rw [row,plus,destBits_exact _ _ hi,actBits_exact]
  unfold PCMDecisionFull.row PCMRawFrameLiteral.spec rowBits
  by_cases h:i/972<w.length
  · simp [h]
  · have he:i/972=w.length:=by omega
    simp [h,he]

def total:WF:=plus (unaryOf id) (num 1)
theorem total_rep:WRep total:=plus_rep _ _ (unaryOf_rep _ PCMIdentity.identity_rep) (num_rep _)
def cap:WF:=dec (times total (num 972))
theorem cap_rep:WRep cap:=dec_rep _ (times_rep _ _ total_rep (num_rep _))
theorem cap_exact (w:Word):(cap w).length+1=(w.length+1)*972:=by
  rw [cap,dec,times_U]
  have ht:total w=U (w.length+1):=plus_U _ _ _ _ _ rfl rfl
  rw [ht,num]
  simp only [U,List.length_replicate,predWord_unary]
  omega
def body (w:Word):Word:=PCMFlattenFull.flatten (tableOf row cap id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten (tableOf row cap id)
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ row_rep cap_rep PCMIdentity.identity_rep)
theorem body_exact (w:Word):body w=bodyBits .decision (PCMRawFrameLiteral.spec w).q
    (PCMDecisionFull.code (PCMRawFrameLiteral.spec w)).rows:=by
  rw [body,tableOf_exact,cap_exact,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks PCMDecisionFull.code
  simp only [PCMRawFrameLiteral.spec,List.map_map,id_eq]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  exact row_exact w i (List.mem_range.mp hi)
def header:WF:=plus total (fun _=>[false])
theorem header_rep:WRep header:=plus_rep _ _ total_rep (ProducerBasic.const_rep _)
def serialize (w:Word):Word:=mark (header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark (plus header body) PCMMarker.marker_rep (plus_rep _ _ header_rep body_rep)
theorem serialize_exact (w:Word):serialize w=markedCode .decision (PCMDecisionFull.code (PCMRawFrameLiteral.spec w)):=by
  rw [serialize,header,plus,body_exact]
  have ht:total w=U (w.length+1):=plus_U _ _ _ _ _ rfl rfl
  rw [ht]
  simp only [markedCode,PCMDecisionFull.code,PCMRawFrameLiteral.spec,U,List.append_assoc,List.singleton_append]

#print axioms phase_rep
#print axioms q_rep
#print axioms row_rep
#print axioms write3_exact
#print axioms destBits_exact
#print axioms actBits_exact
#print axioms row_exact
#print axioms cap_exact
#print axioms body_exact
#print axioms serialize_rep
#print axioms serialize_exact
end ATG.PaperII.ControllerLiteralFrame1067
