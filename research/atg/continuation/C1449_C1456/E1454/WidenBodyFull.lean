import BodyDispatchLink
/-! One fixed true-origin original native source, through widened header
and every widened old serialized row. New flag rows are still separate. -/
namespace ATG.PaperII.WidenBodyFull1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.RowPadNative1333 (widenPad)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.ModeBodyLink1454 (raw finalC emit)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def code:Code:=branchCode WidenHeaderLink1438.code BodyDispatchLink1454.code 0 82

theorem legal:Legal .search code:=branch_legal _ _ _ _ WidenHeaderLink1438.legal BodyDispatchLink1454.legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

def mir (H:Code):Bool:=HeaderWidthMode1430.mir H.q

def data (H:Code) (T:Nat):Config:=BodyOrientation1454.C (mir H) (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))

theorem linked_prefix (H:Code) (T:Nat) (hH:Legal .search H) (hT:H.q+2≤T):
    iterate (step .search (some code) (raw H)) (initial .search (some code) T) (WidenHeaderLink1438.elapsed H.q)=shiftConfig 90 (data H T):=by
  let A:=WidenHeaderLink1438.code
  let F:=raw H
  let c:=initial .search (some A) T
  have nonempty (B:Code) (hb:Legal .search B):B.rows.isEmpty=false:=by
    have hn:0<B.rows.length:=by rw [hb.2.1,search_scans];have h:=hb.1;omega
    cases he:B.rows with
    | nil=>simp [he] at hn
    | cons r rs=>rfl
  have hc:initial .search (some code) T=c:=by
    simp [c,initial,nonempty code legal,nonempty A WidenHeaderLink1438.legal]
  have hi:Inv .search (some A) F T 0 c:=initial_inv _ _ _ _
  rw [hc]
  change iterate (step .search (some (branchCode A BodyDispatchLink1454.code 0 82)) F) c (WidenHeaderLink1438.elapsed H.q)=_
  rw [prefix_iter _ _ _ _ _ _ T 0 _ WidenHeaderLink1438.legal hi (by change 0<90;decide)
    (fun j hj=>HeaderLive1438.live (bodyBits .search H.q H.rows) H.q T j hH.1 hT hj)]
  change branchCfg WidenHeaderLink1438.code.q (WidenHeaderLink1438.code.q+0) (WidenHeaderLink1438.code.q+82) (iterate (step .search (some WidenHeaderLink1438.code) (widthHeader H.q++bodyBits .search H.q H.rows)) (initial .search (some WidenHeaderLink1438.code) T) (WidenHeaderLink1438.elapsed H.q))=_
  rw [WidenHeaderLink1438.run (bodyBits .search H.q H.rows) H.q T hH.1 hT]
  unfold data mir
  cases he:HeaderWidthMode1430.mir H.q <;>
    simp [he,branchCfg,ATG.PaperII.Comparator.branchDest,A,WidenHeaderLink1438.code,SilentProjection1438.prep,SilentProjection1438.code,HeaderWidthMode1430.code,HeaderReadableLink1397.code,HeaderCursorLink1389.code,OriginalHeader1357.code,CursorCycle1389.code,DispatchReaderLink1397.code,DispatchReaderLink1397.readers,SuffixReader1389.code,OrientationDispatch1397.code,WidthModeLink1430.code,WidthModeLink1430.modes,WidthOrientation1430.code,ThresholdNative1365.code,ModeCleanLink1422.code,ModeCleanLink1422.cleanup,ModeCleanup1422.code,RawRewind1413.joined,RawRewind1413.code,RawPulseDriver1413.code,branchCode,shiftConfig,EmitHeader1438.code,EmitHeader1438.C,WidenHeaderLink1438.f,WidenHeaderLink1438.g,BodyOrientation1454.C,CountedCycle1381.out,UnaryHalve1349.cfg,ModeCleanLink1422.modeBit]

theorem output_le_time (q:Nat):(widthHeader (q+2)).length≤WidenHeaderLink1438.elapsed q:=by
  unfold WidenHeaderLink1438.elapsed
  simp [widthHeader]
  omega

theorem ready_inv (H:Code) (T:Nat):Inv .search (some BodyDispatchLink1454.code) (raw H) T (WidenHeaderLink1438.elapsed H.q) (data H T):=by
  have hh:H.q+2≤(raw H).length+1:=by simp [raw,widthHeader]
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=BodyDispatchLink1454.ready_dispatch (mir H) (widenPad H.q) (raw H) T _ _ _ _ hh (output_le_time H.q)
  exact ⟨by change 0≤82;decide,h1,h2,h3,h4,h5,h6⟩

def elapsed (H:Code):Nat:=WidenHeaderLink1438.elapsed H.q+BodyDispatchLink1454.elapsed H

theorem run (H:Code) (T:Nat) (hH:Legal .search H) (hT:H.q+2≤T) (hT':rowWidth .search H.q+1≤T):
    iterate (step .search (some code) (raw H)) (initial .search (some code) T) (elapsed H)=shiftConfig 168 (finalC (mir H) H T):=by
  rw [elapsed,iterate_add,linked_prefix H T hH hT]
  change iterate (step .search (some (branchCode WidenHeaderLink1438.code BodyDispatchLink1454.code 0 82)) (raw H))
    (shiftConfig WidenHeaderLink1438.code.q (data H T)) (BodyDispatchLink1454.elapsed H)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ WidenHeaderLink1438.legal BodyDispatchLink1454.legal (ready_inv H T)]
  unfold data
  rw [BodyDispatchLink1454.run (mir H) H T (WidenHeaderLink1438.elapsed H.q) hH hT' (output_le_time H.q)]
  simp [shiftConfig,WidenHeaderLink1438.code,SilentProjection1438.prep,SilentProjection1438.code,HeaderWidthMode1430.code,HeaderReadableLink1397.code,HeaderCursorLink1389.code,OriginalHeader1357.code,CursorCycle1389.code,DispatchReaderLink1397.code,DispatchReaderLink1397.readers,SuffixReader1389.code,OrientationDispatch1397.code,WidthModeLink1430.code,WidthModeLink1430.modes,WidthOrientation1430.code,ThresholdNative1365.code,ModeCleanLink1422.code,ModeCleanLink1422.cleanup,ModeCleanup1422.code,RawRewind1413.joined,RawRewind1413.code,RawPulseDriver1413.code,EmitHeader1438.code,branchCode] <;> omega

theorem elapsed_bound (H:Code) (hH:Legal .search H):
    elapsed H≤H.q*(2*width H.q+4)+19*H.q+8*width H.q+51+6+(2*width H.q+27+36*H.q*(2*(width H.q+12)+3)):=by
  have h:=WidenHeaderLink1438.elapsed_bound H.q
  unfold elapsed BodyDispatchLink1454.elapsed ModeBodyLink1454.elapsed
  rw [ExtendBodyLink1446.elapsed_legal H hH]
  omega

def control (q d b:Nat):Bool:=
  let H:=CappedSourceResult1292.simpleSearch q d b
  let T:=max (q+2) (rowWidth .search q+1)
  decide (iterate (step .search (some code) (raw H)) (initial .search (some code) T) (elapsed H)=shiftConfig 168 (finalC (mir H) H T))
example:control 1 2 2=true:=by native_decide
example:control 2 3 1=true:=by native_decide
example:control 3 4 1=true:=by native_decide
example:control 5 6 2=true:=by native_decide
example:control 7 8 1=true:=by native_decide
#print axioms legal
#print axioms linked_prefix
#print axioms run
#print axioms elapsed_bound
end ATG.PaperII.WidenBodyFull1454
