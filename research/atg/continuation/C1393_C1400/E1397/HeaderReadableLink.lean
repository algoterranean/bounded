import DispatchReaderLink
/-! True-origin fixed native raw-header width compiler. Actual cyclic
cursor phase, native orientation dispatcher and matching physical suffix
reader execute as one linked original table without state resets. -/
namespace ATG.PaperII.HeaderReadableLink1397
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000

def code:Code:=branchCode HeaderCursorLink1389.code DispatchReaderLink1397.code 0 9

theorem legal:Legal .search code:=branch_legal _ _ _ _ HeaderCursorLink1389.legal DispatchReaderLink1397.legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

def mir (q:Nat):Bool:=CyclicHalve1374.finalMir false (q+1)

def data (q T:Nat):Config:=OrientationDispatch1397.C (mir q) T 0 (q+2-width q) 0 (List.replicate (width q) true)

theorem linked_prefix (D:Bits) (q T:Nat) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (HeaderCursorLink1389.elapsed q)=shiftConfig 21 (data q T):=by
  let A:=HeaderCursorLink1389.code
  let F:=widthHeader q++D
  let c:=initial .search (some A) T
  have hc:initial .search (some code) T=c:=by rfl
  have hi:Inv .search (some A) F T 0 c:=initial_inv _ _ _ _
  rw [hc]
  change iterate (step .search (some (branchCode A DispatchReaderLink1397.code 0 9)) F) c (HeaderCursorLink1389.elapsed q)=_
  rw [prefix_iter _ _ _ _ _ _ T 0 _ HeaderCursorLink1389.legal hi (by change 0<21;decide)
    (fun j hj=>CursorLive1397.live D q T j hT hj),HeaderCursorLink1389.run D q T hT]
  unfold data mir
  rw [OrientationDispatch1397.cursor_ready _ q T _ (by simp)]
  rfl

theorem width_le_elapsed (q:Nat):width q≤HeaderCursorLink1389.elapsed q:=by
  have hw:=SuffixReader1389.width_le q
  unfold HeaderCursorLink1389.elapsed OriginalHeader1357.loadTime
  omega

theorem ready_inv (D:Bits) (q T:Nat):
    Inv .search (some DispatchReaderLink1397.code) (widthHeader q++D) T (HeaderCursorLink1389.elapsed q) (data q T):=by
  have hh:q+2-width q≤(widthHeader q++D).length+1:=by
    have h:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
    omega
  have ho:(List.replicate (width q) true).length≤HeaderCursorLink1389.elapsed q:=by simpa using width_le_elapsed q
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=DispatchReaderLink1397.ready_dispatch (mir q) (widthHeader q++D) T _ _ _ hh ho
  exact ⟨Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

def elapsed (q:Nat):Nat:=HeaderCursorLink1389.elapsed q+2+(2*(width q-1)+3)

theorem run (D:Bits) (q T:Nat) (hT:q+2≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 26 (SuffixReader1389.C (!(mir q)) T 3 (q+2) 0 (width q) (List.replicate (width q) true)):=by
  have hw:=SuffixReader1389.width_le q
  have ho:(List.replicate (width q) true).length≤HeaderCursorLink1389.elapsed q:=by simpa using width_le_elapsed q
  rw [show elapsed q=HeaderCursorLink1389.elapsed q+(2+(2*(width q-1)+3)) by unfold elapsed;omega,
    iterate_add,linked_prefix D q T hT]
  change iterate (step .search (some (branchCode HeaderCursorLink1389.code DispatchReaderLink1397.code 0 9)) (widthHeader q++D))
    (shiftConfig HeaderCursorLink1389.code.q (data q T)) (2+(2*(width q-1)+3))=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ HeaderCursorLink1389.legal DispatchReaderLink1397.legal (ready_inv D q T)]
  unfold data
  rw [DispatchReaderLink1397.run (mir q) D q T (HeaderCursorLink1389.elapsed q) _ (by omega) ho]
  simp [shiftConfig,HeaderCursorLink1389.code,branchCode,OriginalHeader1357.code,CursorCycle1389.code] <;> omega

theorem elapsed_linear (q:Nat):elapsed q≤16*q+24:=by
  have hw:=SuffixReader1389.width_le q
  have ht:=HeaderCursorLink1389.elapsed_linear q
  unfold elapsed
  omega

def control (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (elapsed q)=
      shiftConfig 26 (SuffixReader1389.C (!(mir q)) T 3 (q+2) 0 (width q) (List.replicate (width q) true)))
example:control 0 2 []=true:=by native_decide
example:control 1 3 [true,false]=true:=by native_decide
example:control 2 4 [true,false]=true:=by native_decide
example:control 3 5 [false,true]=true:=by native_decide
example:control 7 9 [false,true]=true:=by native_decide
example:control 8 10 []=true:=by native_decide
example:control 31 33 [true,true,false]=true:=by native_decide
#print axioms legal
#print axioms linked_prefix
#print axioms run
#print axioms elapsed_linear
end ATG.PaperII.HeaderReadableLink1397
