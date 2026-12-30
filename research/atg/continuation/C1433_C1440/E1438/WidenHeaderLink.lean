import EmitHeader
/-! True-origin silent width/mode preparation, then actual q+2 header
emission. One fixed original native source; no output reset assumption. -/
namespace ATG.PaperII.WidenHeaderLink1438
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add tab put)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def code:Code:=branchCode SilentProjection1438.prep EmitHeader1438.code 0 5

theorem legal:Legal .search code:=branch_legal _ _ _ _ SilentProjection1438.prep_legal EmitHeader1438.legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

def f (q:Nat):Nat→Nat:=if HeaderWidthMode1430.mir q then ModeCleanup1422.aux (ModeCleanLink1422.modeBit q) else countCell (width q)
def g (q:Nat):Nat→Nat:=if HeaderWidthMode1430.mir q then countCell (width q) else ModeCleanup1422.aux (ModeCleanLink1422.modeBit q)

theorem aux_lt (mode:Bool) (j:Nat):ModeCleanup1422.aux mode j<3:=by
  unfold ModeCleanup1422.aux put
  split
  · cases mode <;> decide
  · exact count_lt _ _

theorem f_lt (q j:Nat):f q j<3:=by unfold f;split;exact aux_lt _ _;exact count_lt _ _
theorem g_lt (q j:Nat):g q j<3:=by unfold g;split;exact count_lt _ _;exact aux_lt _ _

theorem f_origin (q:Nat):f q 0=2:=by unfold f;split;exact ModeCleanup1422.aux_origin _;rfl
theorem g_origin (q:Nat):g q 0=2:=by unfold g;split;rfl;exact ModeCleanup1422.aux_origin _

def ready (q T:Nat):Config:=EmitHeader1438.C T 0 (q+2) (f q) (g q) []

theorem linked_prefix (D:Bits) (q T:Nat) (hq:0<q) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (HeaderWidthMode1430.elapsed q)=shiftConfig 86 (ready q T):=by
  let A:=SilentProjection1438.prep
  let F:=widthHeader q++D
  let c:=initial .search (some A) T
  have hc:initial .search (some code) T=c:=rfl
  have hi:Inv .search (some A) F T 0 c:=initial_inv _ _ _ _
  rw [hc]
  change iterate (step .search (some (branchCode A EmitHeader1438.code 0 5)) F) c (HeaderWidthMode1430.elapsed q)=_
  rw [prefix_iter _ _ _ _ _ _ T 0 _ SilentProjection1438.prep_legal hi (by change 0<86;decide)
    (fun j hj=>SilentProjection1438.prep_live D q T j hq hT hj),SilentProjection1438.prep_run D q T hq hT]
  cases he:HeaderWidthMode1430.mir q <;>
    simp [he,branchCfg,ATG.PaperII.Comparator.branchDest,A,SilentProjection1438.prep,SilentProjection1438.code,HeaderWidthMode1430.code,HeaderReadableLink1397.code,HeaderCursorLink1389.code,OriginalHeader1357.code,CursorCycle1389.code,DispatchReaderLink1397.code,DispatchReaderLink1397.readers,SuffixReader1389.code,OrientationDispatch1397.code,WidthModeLink1430.code,WidthModeLink1430.modes,WidthOrientation1430.code,ThresholdNative1365.code,ModeCleanLink1422.code,ModeCleanLink1422.cleanup,ModeCleanup1422.code,RawRewind1413.joined,RawRewind1413.code,RawPulseDriver1413.code,branchCode,shiftConfig,SilentProjection1438.clear,ready,EmitHeader1438.C,f,g,ModeCleanup1422.C,ThresholdNative1365.orient,CountedCycle1381.out,UnaryHalve1349.cfg,UnaryHalve1349.flipCfg]

theorem ready_inv (D:Bits) (q T:Nat):
    Inv .search (some EmitHeader1438.code) (widthHeader q++D) T (HeaderWidthMode1430.elapsed q) (ready q T):=by
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  simp [PaperI.Native.Inv,ready,EmitHeader1438.C,CountedCycle1381.out,UnaryHalve1349.cfg,EmitHeader1438.code,codeQ,tapes,tab,hh]
  exact ⟨by simp [widthHeader],fun a ha=>f_lt _ _,fun a ha=>g_lt _ _⟩

def elapsed (q:Nat):Nat:=HeaderWidthMode1430.elapsed q+(2*q+6)

theorem run (D:Bits) (q T:Nat) (hq:0<q) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 86 (EmitHeader1438.C T 4 (q+2) (f q) (g q) (widthHeader (q+2))):=by
  rw [elapsed,iterate_add,linked_prefix D q T hq hT]
  change iterate (step .search (some (branchCode SilentProjection1438.prep EmitHeader1438.code 0 5)) (widthHeader q++D))
    (shiftConfig SilentProjection1438.prep.q (ready q T)) (2*q+6)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ SilentProjection1438.prep_legal EmitHeader1438.legal (ready_inv D q T)]
  unfold ready
  rw [EmitHeader1438.run D q T (f q) (g q) [] (f_lt q 0) (g_lt q 0)]
  rfl

theorem elapsed_bound (q:Nat):elapsed q≤q*(2*width q+4)+19*q+8*width q+51:=by
  have h:=HeaderWidthMode1430.elapsed_bound q
  unfold elapsed
  omega

def control (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=shiftConfig 86 (EmitHeader1438.C T 4 (q+2) (f q) (g q) (widthHeader (q+2))))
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
end ATG.PaperII.WidenHeaderLink1438
