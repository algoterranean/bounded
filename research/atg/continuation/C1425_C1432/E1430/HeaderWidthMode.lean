import WidthModeLink
/-! True-origin fixed original native raw descriptor -> readable width AND
physical q+2 widening mode, with actual cursor restoration. -/
namespace ATG.PaperII.HeaderWidthMode1430
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def code:Code:=branchCode HeaderReadableLink1397.code WidthModeLink1430.code 0 58

theorem legal:Legal .search code:=branch_legal _ _ _ _ HeaderReadableLink1397.legal WidthModeLink1430.legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

def mir (q:Nat):Bool:=!(HeaderReadableLink1397.mir q)

def data (q T:Nat):Config:=WidthOrientation1430.C (mir q) T 0 (q+2) 0 (width q) (List.replicate (width q) true)

theorem linked_prefix (D:Bits) (q T:Nat) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (HeaderReadableLink1397.elapsed q)=shiftConfig 29 (data q T):=by
  let A:=HeaderReadableLink1397.code
  let F:=widthHeader q++D
  let c:=initial .search (some A) T
  have hc:initial .search (some code) T=c:=rfl
  have hi:Inv .search (some A) F T 0 c:=initial_inv _ _ _ _
  rw [hc]
  change iterate (step .search (some (branchCode A WidthModeLink1430.code 0 58)) F) c (HeaderReadableLink1397.elapsed q)=_
  rw [prefix_iter _ _ _ _ _ _ T 0 _ HeaderReadableLink1397.legal hi (by change 0<29;decide)
    (fun j hj=>ReadableLive1430.live D q T j hT hj),HeaderReadableLink1397.run D q T hT]
  unfold data mir
  rw [WidthOrientation1430.ready_from_width]
  cases h:(!HeaderReadableLink1397.mir q) <;> simp [h,branchCfg,ATG.PaperII.Comparator.branchDest,A,HeaderReadableLink1397.code,HeaderCursorLink1389.code,OriginalHeader1357.code,CursorCycle1389.code,DispatchReaderLink1397.code,DispatchReaderLink1397.readers,SuffixReader1389.code,OrientationDispatch1397.code,branchCode,shiftConfig,ReaderLive1397.state_of] <;> simp [SuffixReader1389.C,ThresholdNative1365.orient,CountedCycle1381.out,UnaryHalve1349.cfg,UnaryHalve1349.flipCfg]

theorem width_le_time (q:Nat):width q≤HeaderReadableLink1397.elapsed q:=by
  have h:=HeaderReadableLink1397.width_le_elapsed q
  unfold HeaderReadableLink1397.elapsed
  omega

theorem ready_inv (D:Bits) (q T:Nat):
    Inv .search (some WidthModeLink1430.code) (widthHeader q++D) T (HeaderReadableLink1397.elapsed q) (data q T):=by
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have ho:(List.replicate (width q) true).length≤HeaderReadableLink1397.elapsed q:=by simpa using width_le_time q
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=WidthModeLink1430.ready_dispatch (mir q) (widthHeader q++D) T _ _ _ _ hh ho
  exact ⟨by change 0≤58;decide,h1,h2,h3,h4,h5,h6⟩

def elapsed (q:Nat):Nat:=HeaderReadableLink1397.elapsed q+WidthModeLink1430.elapsed q

theorem run (D:Bits) (q T:Nat) (hq:0<q) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 82 (ModeCleanup1422.C (mir q) T 4 (q+2) 0 0 (countCell (width q)) (ModeCleanup1422.aux (ModeCleanLink1422.modeBit q)) (List.replicate (width q) true)):=by
  have hw:=ResourceBudget1422.width_capacity q
  have ho:(List.replicate (width q) true).length≤HeaderReadableLink1397.elapsed q:=by simpa using width_le_time q
  rw [elapsed,iterate_add,linked_prefix D q T hT]
  change iterate (step .search (some (branchCode HeaderReadableLink1397.code WidthModeLink1430.code 0 58)) (widthHeader q++D))
    (shiftConfig HeaderReadableLink1397.code.q (data q T)) (WidthModeLink1430.elapsed q)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ HeaderReadableLink1397.legal WidthModeLink1430.legal (ready_inv D q T)]
  unfold data
  rw [WidthModeLink1430.run (mir q) D q T (HeaderReadableLink1397.elapsed q) _ hq (by omega) ho]
  simp [shiftConfig,HeaderReadableLink1397.code,HeaderCursorLink1389.code,OriginalHeader1357.code,CursorCycle1389.code,DispatchReaderLink1397.code,DispatchReaderLink1397.readers,SuffixReader1389.code,OrientationDispatch1397.code,branchCode] <;> omega

theorem elapsed_bound (q:Nat):elapsed q≤q*(2*width q+4)+17*q+8*width q+45:=by
  have h:=ResourceBudget1422.stage_bound q
  unfold ResourceBudget1422.stageSum at h
  unfold elapsed WidthModeLink1430.elapsed ModeCleanLink1422.elapsed ModeCleanLink1422.modeTime
  omega

def control (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 82 (ModeCleanup1422.C (mir q) T 4 (q+2) 0 0 (countCell (width q)) (ModeCleanup1422.aux (ModeCleanLink1422.modeBit q)) (List.replicate (width q) true)))
example:control 1 3 []=true:=by native_decide
example:control 2 4 [true,false]=true:=by native_decide
example:control 3 5 [false,true]=true:=by native_decide
example:control 5 7 []=true:=by native_decide
example:control 6 8 [true]=true:=by native_decide
example:control 7 9 [false]=true:=by native_decide
example:control 8 10 []=true:=by native_decide
example:control 14 16 [true,true,false]=true:=by native_decide

#print axioms legal
#print axioms linked_prefix
#print axioms run
#print axioms elapsed_bound
end ATG.PaperII.HeaderWidthMode1430
