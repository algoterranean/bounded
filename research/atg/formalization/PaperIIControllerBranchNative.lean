import PaperIIControllerRelocateBlock
import PaperIIDynamicStages
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerBranchNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMCodeShape ConePack Loader Comparator
open CanonicalClockNative (U)
open ControllerRelocateBlock (mapRow qWord_exact)
open ControllerRelocateRow (mappedDest)
noncomputable section

def input (C D:Code) (yes no:Nat):Word:=encode [markedCode .decision C,markedCode .decision D,U yes,U no]
def qC (w:Word):Word:=qWord (nth 0 w)
def qD (w:Word):Word:=qWord (nth 1 w)
theorem qC_rep:WRep qC:=wordComp qWord (nth 0) qWord_rep (nth_rep 0)
theorem qD_rep:WRep qD:=wordComp qWord (nth 1) qWord_rep (nth_rep 1)
def total (w:Word):Word:=qC w++qD w
theorem total_rep:WRep total:=ProducerClockFields.append_rep _ _ qC_rep qD_rep
def yesAbs (w:Word):Word:=qC w++nth 2 w
theorem yesAbs_rep:WRep yesAbs:=ProducerClockFields.append_rep _ _ qC_rep (nth_rep 2)
def noAbs (w:Word):Word:=qC w++nth 3 w
theorem noAbs_rep:WRep noAbs:=ProducerClockFields.append_rep _ _ qC_rep (nth_rep 3)
def totalPlus (w:Word):Word:=total w++[true]
theorem totalPlus_rep:WRep totalPlus:=ProducerClockFields.append_rep _ _ total_rep (ProducerBasic.const_rep _)

def cBlockInput:Word→Word:=packFields [nth 0,total,fun _=>[],yesAbs,noAbs]
theorem cBlockInput_rep:WRep cBlockInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  exact nth_rep 0
  exact total_rep
  exact ProducerBasic.const_rep []
  exact yesAbs_rep
  exact noAbs_rep
def dBlockInput:Word→Word:=packFields [nth 1,total,qC,total,totalPlus]
theorem dBlockInput_rep:WRep dBlockInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  exact nth_rep 1
  exact total_rep
  exact qC_rep
  exact total_rep
  exact totalPlus_rep
def header (w:Word):Word:=total w++[false]
theorem header_rep:WRep header:=ProducerClockFields.append_rep _ _ total_rep (ProducerBasic.const_rep _)
def first (w:Word):Word:=ControllerRelocateBlock.block (cBlockInput w)
theorem first_rep:WRep first:=wordComp ControllerRelocateBlock.block cBlockInput ControllerRelocateBlock.block_rep cBlockInput_rep
def second (w:Word):Word:=ControllerRelocateBlock.block (dBlockInput w)
theorem second_rep:WRep second:=wordComp ControllerRelocateBlock.block dBlockInput ControllerRelocateBlock.block_rep dBlockInput_rep
def serialize (w:Word):Word:=mark (header w++first w++second w)
theorem serialize_rep:WRep serialize:=wordComp mark (fun w=>header w++first w++second w) PCMMarker.marker_rep
  (ProducerClockFields.append_rep _ _ (ProducerClockFields.append_rep _ _ header_rep first_rep) second_rep)

theorem total_exact (C D:Code) (yes no:Nat) (hc:Legal .decision C) (hd:Legal .decision D):
    qC (input C D yes no)=U C.q ∧ qD (input C D yes no)=U D.q ∧
    total (input C D yes no)=U (C.q+D.q) :=by
  have hC:qC (input C D yes no)=U C.q:=by
    rw [qC,show nth 0 (input C D yes no)=markedCode .decision C from nth_encode _ _ (by simp),qWord_exact _ hc]
  have hD:qD (input C D yes no)=U D.q:=by
    rw [qD,show nth 1 (input C D yes no)=markedCode .decision D from nth_encode _ _ (by simp),qWord_exact _ hd]
  refine ⟨hC,hD,?_⟩
  rw [total,hC,hD]
  exact (List.replicate_add _ _ _).symm

theorem cInput_exact (C D:Code) (yes no:Nat) (hc:Legal .decision C) (hd:Legal .decision D):
    cBlockInput (input C D yes no)=ControllerRelocateBlock.input C (C.q+D.q) 0 (C.q+yes) (C.q+no) :=by
  let w:=input C D yes no
  obtain ⟨hC,hD,hT⟩:=total_exact C D yes no hc hd
  change qC w=U C.q at hC
  change total w=U (C.q+D.q) at hT
  have h0:nth 0 w=markedCode .decision C:=nth_encode _ _ (by simp)
  have h2:nth 2 w=U yes:=nth_encode _ _ (by simp)
  have h3:nth 3 w=U no:=nth_encode _ _ (by simp)
  have hy:yesAbs w=U (C.q+yes):=by rw [yesAbs,hC,h2];exact (List.replicate_add _ _ _).symm
  have hn:noAbs w=U (C.q+no):=by rw [noAbs,hC,h3];exact (List.replicate_add _ _ _).symm
  unfold cBlockInput packFields ControllerRelocateBlock.input
  change (encode ([nth 0,total,fun _=>[],yesAbs,noAbs].map (fun f=>f w)))=_
  simp only [List.map_cons,List.map_nil,h0,hT,hy,hn]
  rfl

theorem dInput_exact (C D:Code) (yes no:Nat) (hc:Legal .decision C) (hd:Legal .decision D):
    dBlockInput (input C D yes no)=ControllerRelocateBlock.input D (C.q+D.q) C.q (C.q+D.q) (C.q+D.q+1) :=by
  let w:=input C D yes no
  obtain ⟨hC,hD,hT⟩:=total_exact C D yes no hc hd
  change qC w=U C.q at hC
  change total w=U (C.q+D.q) at hT
  have h1:nth 1 w=markedCode .decision D:=nth_encode _ _ (by simp)
  have hp:totalPlus w=U (C.q+D.q+1):=by
    rw [totalPlus,hT]
    simp [U,List.replicate_succ']
  unfold dBlockInput packFields ControllerRelocateBlock.input
  change (encode ([nth 1,total,qC,total,totalPlus].map (fun f=>f w)))=_
  simp only [List.map_cons,List.map_nil,h1,hC,hT,hp]

theorem cMap (C D:Code) (yes no:Nat):
    mapRow C.q 0 (C.q+yes) (C.q+no)=branchRow C.q (C.q+yes) (C.q+no):=by
  funext r
  simp [mapRow,mappedDest,branchRow,branchDest]

theorem dMap (C D:Code):
    mapRow D.q C.q (C.q+D.q) (C.q+D.q+1)=shiftRow C.q:=by
  funext r
  unfold mapRow mappedDest shiftRow
  by_cases h:r.dest=D.q <;> by_cases h':r.dest=D.q+1 <;> simp [h,h',Nat.add_assoc]

theorem serialize_exact (C D:Code) (yes no:Nat) (hc:Legal .decision C) (hd:Legal .decision D)
    (hy:yes≤D.q+1) (hn:no≤D.q+1):
    serialize (input C D yes no)=markedCode .decision (branchCode C D yes no) :=by
  let w:=input C D yes no
  have hT:= (total_exact C D yes no hc hd).2.2
  have hcb:∀ r∈C.rows,mappedDest C.q 0 (C.q+yes) (C.q+no) r.dest≤C.q+D.q+1:=by
    intro r hr
    have h:=(rowOK_iff _ _ _).mp (hc.2.2 _ hr) |>.1
    unfold mappedDest
    split <;> try omega
    split <;> omega
  have hdb:∀ r∈D.rows,mappedDest D.q C.q (C.q+D.q) (C.q+D.q+1) r.dest≤C.q+D.q+1:=by
    intro r hr
    have h:=(rowOK_iff _ _ _).mp (hd.2.2 _ hr) |>.1
    unfold mappedDest
    split <;> try omega
    split <;> omega
  rw [serialize,header,hT,first,cInput_exact _ _ _ _ hc hd,ControllerRelocateBlock.block_exact _ _ _ _ _ hc hcb,
    second,dInput_exact _ _ _ _ hc hd,ControllerRelocateBlock.block_exact _ _ _ _ _ hd hdb,cMap C D yes no,dMap C D]
  unfold markedCode branchCode bodyBits blocks
  simp [U,List.map_append,List.flatten_append,List.append_assoc]

#print axioms serialize_rep
#print axioms total_exact
#print axioms cInput_exact
#print axioms dInput_exact
#print axioms cMap
#print axioms dMap
#print axioms serialize_exact
end
end ATG.PaperII.ControllerBranchNative
