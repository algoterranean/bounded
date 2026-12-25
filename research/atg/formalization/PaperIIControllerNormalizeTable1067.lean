import PaperIIControllerNormalizeAddress1067
import PaperIIControllerNormalizeSourceRow
import PaperIIControllerCleanupRows

/-! Entire actual native normalized five-work search controller table,
emitted from a genuine supplied search code and literal virtual input x.
The finite row address enumerates the genuine serialized transition
table, not execution of the underlying search program. -/
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
namespace ATG.PaperII.ControllerNormalizeTable1067
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull PCMRecordHeadStep PCMTraceDims ConePack Loader
open ControllerWordOps ControllerNormalizeAddress1067 PCMPermitTableAlgebra
open CanonicalClockNative (U)

def sourceRecord (w:Word):Word:=ControllerNormalizeSourceRow.selected (sourceArgs w)
theorem sourceRecord_rep:WRep sourceRecord:=
  wordComp ControllerNormalizeSourceRow.selected sourceArgs ControllerNormalizeSourceRow.selected_rep sourceArgs_rep
def liveArg:WF:=packFields [oldQ,data,virtHead,sourceRecord]
theorem liveArg_rep:WRep liveArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact oldQ_rep
  · exact data_rep
  · exact virtHead_rep
  · exact sourceRecord_rep
def liveRow (w:Word):Word:=ControllerNormalizeTranslate1066.translatedRow (liveArg w)
theorem liveRow_rep:WRep liveRow:=
  wordComp ControllerNormalizeTranslate1066.translatedRow liveArg ControllerNormalizeTranslate1066.translatedRow_rep liveArg_rep
def setupRow (w:Word):Word:=ControllerCleanupRows.setup (cleanupArgs w)
theorem setupRow_rep:WRep setupRow:=
  wordComp ControllerCleanupRows.setup cleanupArgs ControllerCleanupRows.setup_rep cleanupArgs_rep
def cleanRow (w:Word):Word:=ControllerCleanupRows.clean (cleanupArgs w)
theorem cleanRow_rep:WRep cleanRow:=
  wordComp ControllerCleanupRows.clean cleanupArgs ControllerCleanupRows.clean_rep cleanupArgs_rep
def row (w:Word):Word:=
  if setupTest w then setupRow w else if liveTest w then liveRow w else cleanRow w
theorem row_rep:WRep row:=sel_rep _ _ _ setupTest_rep setupRow_rep
  (sel_rep _ _ _ liveTest_rep liveRow_rep cleanRow_rep)

theorem liveArg_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C)
    (h0 : 0 < i / 972)(hl : i / 972 < NormalizedSearch.base C x):
    liveArg (input C x i)=ControllerNormalizeTranslate1066.input C x
      ((i/972-1)%NormalizedSearch.W x)
      (NormalizedSearch.sourceRow C x ((i/972-1)/NormalizedSearch.W x)
        ((i/972-1)%NormalizedSearch.W x) ((i%243)%27/3)):=by
  obtain ⟨hs,hh⟩:=live_bounds C x i h0 hl
  have hr:sourceRecord (input C x i)=PCMRecordCanonical.codeRecord C.q
      (NormalizedSearch.sourceRow C x ((i/972-1)/NormalizedSearch.W x)
        ((i/972-1)%NormalizedSearch.W x) ((i%243)%27/3)):=by
    rw [sourceRecord,sourceArgs_exact]
    exact ControllerNormalizeSourceRow.selected_exact _ _ _ _ _ hc hs (by omega)
  simp only [liveArg,packFields,List.map_cons,List.map_nil,oldQ_exact _ _ _ hc,data_exact,virtHead_exact,hr]
  rfl

theorem liveRow_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C)
    (h0 : 0 < i / 972)(hl : i / 972 < NormalizedSearch.base C x):
    liveRow (input C x i)=rowBits .decision (NormalizedSearch.q C x)
      (NormalizedSearch.translate C x ((i/972-1)%NormalizedSearch.W x)
       (NormalizedSearch.sourceRow C x ((i/972-1)/NormalizedSearch.W x)
         ((i/972-1)%NormalizedSearch.W x) ((i%243)%27/3))):=by
  obtain ⟨hs,hh⟩:=live_bounds C x i h0 hl
  rw [liveRow,liveArg_exact _ _ _ hc h0 hl]
  apply ControllerNormalizeTranslate1066.translatedRow_exact _ _ _ _ hh
  apply live_source_legal _ _ _ _ _ hc hs
  have h:=Nat.mod_lt (i%243) (by decide:0<27)
  omega

theorem setupRow_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    setupRow (input C x i)=rowBits .decision (NormalizedSearch.q C x) (NormalizedSearch.setup C x):=by
  rw [setupRow,cleanupArgs_exact _ _ _ hc]
  exact ControllerCleanupRows.setup_exact _ _ _ _ _ _ C x
theorem cleanRow_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    cleanRow (input C x i)=rowBits .decision (NormalizedSearch.q C x)
      (NormalizedSearch.cleanRow C x (i/972) ((i%243)%81/27)
        ((i%243)%27/9) ((i%243)%9/3) ((i%243)%3)):=by
  rw [cleanRow,cleanupArgs_exact _ _ _ hc]
  apply ControllerCleanupRows.clean_exact
  all_goals omega

theorem row_exact (C:Code)(x:Word)(i:Nat)(hc:Legal .search C):
    row (input C x i)=rowBits .decision (NormalizedSearch.q C x)
      (NormalizedSearch.row C x (i/972) (i%243)):=by
  unfold row
  by_cases h0 : i / 972 = 0
  · rw [if_pos ((setupTest_exact _ _ _).mpr h0),setupRow_exact _ _ _ hc,
      NormalizedSearch.row,if_pos h0]
  · rw [if_neg (fun h=>h0 ((setupTest_exact _ _ _).mp h))]
    by_cases hl : i / 972 < NormalizedSearch.base C x
    · rw [if_pos ((liveTest_exact _ _ _ hc).mpr hl),liveRow_exact _ _ _ hc (by omega) hl,
        NormalizedSearch.row,if_neg h0,if_pos hl]
    · rw [if_neg (fun h=>hl ((liveTest_exact _ _ _ hc).mp h)),cleanRow_exact _ _ _ hc,
        NormalizedSearch.row,if_neg h0,if_neg hl]

def contextArg (w:Word):Word:=pairRaw [] w
theorem contextArg_rep:WRep contextArg:=PCMPairFull.pair _ _ (ProducerBasic.const_rep []) PCMIdentity.identity_rep
def contextQ (w:Word):Word:=newQ (contextArg w)
theorem contextQ_rep:WRep contextQ:=wordComp newQ contextArg newQ_rep contextArg_rep
theorem contextQ_exact (C:Code)(x:Word)(hc:Legal .search C):
    contextQ (ctx C x)=U (NormalizedSearch.q C x):=newQ_exact C x 0 hc
def rowCount:WF:=times contextQ (num 972)
theorem rowCount_rep:WRep rowCount:=times_rep _ _ contextQ_rep (num_rep _)
theorem rowCount_exact (C:Code)(x:Word)(hc:Legal .search C):
    rowCount (ctx C x)=U (NormalizedSearch.q C x*972):=by
  rw [rowCount,times_U,contextQ_exact _ _ hc,num]
  simp [U]
def cap :WF:=dec rowCount
theorem cap_rep:WRep cap:=dec_rep _ rowCount_rep
theorem cap_exact (C:Code)(x:Word)(hc:Legal .search C):
    (cap (ctx C x)).length+1=NormalizedSearch.q C x*972:=by
  rw [cap,dec,rowCount_exact _ _ hc]
  simp only [U,predWord_unary,List.length_replicate]
  have hp:0<NormalizedSearch.q C x:=by unfold NormalizedSearch.q NormalizedSearch.base;omega
  omega
def body (w:Word):Word:=PCMFlattenFull.flatten (tableOf row cap id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten (tableOf row cap id)
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ row_rep cap_rep PCMIdentity.identity_rep)
theorem body_exact (C:Code)(x:Word)(hc:Legal .search C):
    body (ctx C x)=bodyBits .decision (NormalizedSearch.q C x) (NormalizedSearch.code C x).rows:=by
  rw [body,tableOf_exact,cap_exact _ _ hc,PCMFlattenFull.flatten_encoded]
  unfold bodyBits blocks NormalizedSearch.code
  simp only [List.map_map,id_eq]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  exact row_exact C x i hc
def header:WF:=plus contextQ (fun _=>[false])
theorem header_rep:WRep header:=plus_rep _ _ contextQ_rep (ProducerBasic.const_rep _)
def serialize (w:Word):Word:=mark (header w++body w)
theorem serialize_rep:WRep serialize:=
  wordComp mark (plus header body) PCMMarker.marker_rep (plus_rep _ _ header_rep body_rep)
theorem serialize_exact (C:Code)(x:Word)(hc:Legal .search C):
    serialize (ctx C x)=markedCode .decision (NormalizedSearch.code C x):=by
  unfold serialize header plus markedCode
  rw [contextQ_exact _ _ hc,body_exact _ _ hc]
  simp only [U,NormalizedSearch.code,List.append_assoc,List.singleton_append]

#print axioms liveArg_rep
#print axioms liveRow_rep
#print axioms row_rep
#print axioms liveArg_exact
#print axioms liveRow_exact
#print axioms setupRow_exact
#print axioms cleanRow_exact
#print axioms row_exact
#print axioms contextQ_exact
#print axioms cap_exact
#print axioms body_exact
#print axioms serialize_rep
#print axioms serialize_exact
end ATG.PaperII.ControllerNormalizeTable1067
