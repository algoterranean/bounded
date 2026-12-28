import HeaderReadableLink
/-! Strict live-prefix of the complete actual E1397 true-origin readable
width source. Needed to redirect its terminal into real mode dispatcher. -/
namespace ATG.PaperII.ReadableLive1430
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option linter.unusedSimpArgs false

theorem readers_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hT:width q≤T) (ho:o.length≤i) (hj:j<2*(width q-1)+3):
    (iterate (step .search (some DispatchReaderLink1397.readers) (widthHeader q++D))
      (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 (q+2-width q) 0 0 o)) j).state<6:=by
  let F:=widthHeader q++D
  have hh:q+2-width q≤F.length+1:=by
    have h:q+2≤F.length+1:=by simp [F,widthHeader]
    omega
  cases mir
  · have hr:Inv .search (some (SuffixReader1389.code true)) F T i (SuffixReader1389.C true T 0 (q+2-width q) 0 0 o):=DispatchReaderLink1397.ready_reader false F T _ i o hh ho
    change (iterate (step .search (some (branchCode (SuffixReader1389.code true) (SuffixReader1389.code false) 3 4)) F)
      (SuffixReader1389.C true T 0 (q+2-width q) 0 0 o) j).state<6
    rw [prefix_iter _ _ _ _ _ _ T i _ (SuffixReader1389.legal _) hr (by change 0<3;decide)
      (fun k hk=>ReaderLive1397.raw_live true D q T k o hT (by omega))]
    have hs:=ReaderLive1397.raw_live true D q T j o hT hj
    change (iterate _ _ j).state<(SuffixReader1389.code true).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<3 at hs
    omega
  · have hr:Inv .search (some (SuffixReader1389.code false)) F T i (SuffixReader1389.C false T 0 (q+2-width q) 0 0 o):=DispatchReaderLink1397.ready_reader true F T _ i o hh ho
    change (iterate (step .search (some (branchCode (SuffixReader1389.code true) (SuffixReader1389.code false) 3 4)) F)
      (shiftConfig (SuffixReader1389.code true).q (SuffixReader1389.C false T 0 (q+2-width q) 0 0 o)) j).state<6
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (SuffixReader1389.legal _) (SuffixReader1389.legal _) hr]
    have hs:=ReaderLive1397.raw_live false D q T j o hT hj
    change 3+(iterate (step .search (some (SuffixReader1389.code false)) F) (SuffixReader1389.C false T 0 (q+2-width q) 0 0 o) j).state<6
    change (iterate (step .search (some (SuffixReader1389.code false)) F) (SuffixReader1389.C false T 0 (q+2-width q) 0 0 o) j).state<3 at hs
    omega

theorem dispatch_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hT:width q≤T) (ho:o.length≤i) (hj:j<2+(2*(width q-1)+3)):
    (iterate (step .search (some DispatchReaderLink1397.code) (widthHeader q++D)) (OrientationDispatch1397.C mir T 0 (q+2-width q) 0 o) j).state<8:=by
  let F:=widthHeader q++D
  have hh:q+2-width q≤F.length+1:=by
    have h:q+2≤F.length+1:=by simp [F,widthHeader]
    omega
  by_cases h:j<2
  · change (iterate (step .search (some (branchCode OrientationDispatch1397.code DispatchReaderLink1397.readers 0 3)) F) (OrientationDispatch1397.C mir T 0 (q+2-width q) 0 o) j).state<8
    rw [prefix_iter _ _ _ _ _ _ T i _ OrientationDispatch1397.legal (DispatchReaderLink1397.ready_dispatch mir F T _ i o hh ho) (by change 0<2;decide)
      (fun k hk=>OrientationDispatch1397.live mir F T _ k o hh (by omega))]
    have hs:=OrientationDispatch1397.live mir F T (q+2-width q) j o hh h
    change (iterate _ _ j).state<OrientationDispatch1397.code.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<2 at hs
    omega
  · let k:=j-2
    have hk:k<2*(width q-1)+3:=by dsimp [k];omega
    rw [show j=2+k by dsimp [k];omega,iterate_add,DispatchReaderLink1397.dispatch mir F T _ i o (by have h:=SuffixReader1389.width_pos q;omega) hh ho]
    change (iterate (step .search (some (branchCode OrientationDispatch1397.code DispatchReaderLink1397.readers 0 3)) F)
      (shiftConfig OrientationDispatch1397.code.q (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 (q+2-width q) 0 0 o))) k).state<8
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ OrientationDispatch1397.legal DispatchReaderLink1397.readers_legal (DispatchReaderLink1397.ready_readers mir F T _ i o hh ho)]
    have hs:=readers_live mir D q T i k o hT ho hk
    change 2+(iterate (step .search (some DispatchReaderLink1397.readers) F) (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 (q+2-width q) 0 0 o)) k).state<8
    change (iterate (step .search (some DispatchReaderLink1397.readers) F) (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 (q+2-width q) 0 0 o)) k).state<6 at hs
    omega

theorem live (D:Bits) (q T j:Nat) (hT:q+2≤T) (hj:j<HeaderReadableLink1397.elapsed q):
    (iterate (step .search (some HeaderReadableLink1397.code) (widthHeader q++D)) (initial .search (some HeaderReadableLink1397.code) T) j).state<29:=by
  let F:=widthHeader q++D
  let A:=HeaderCursorLink1389.code
  let c:=initial .search (some A) T
  by_cases h:j<HeaderCursorLink1389.elapsed q
  · change (iterate (step .search (some (branchCode A DispatchReaderLink1397.code 0 9)) F) c j).state<29
    rw [prefix_iter _ _ _ _ _ _ T 0 j HeaderCursorLink1389.legal (initial_inv _ _ _ _) (by change 0<21;decide)
      (fun k hk=>CursorLive1397.live D q T k hT (by omega))]
    have hs:=CursorLive1397.live D q T j hT h
    change (iterate (step .search (some A) F) c j).state<A.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<21 at hs
    omega
  · let k:=j-HeaderCursorLink1389.elapsed q
    have hk:k<2+(2*(width q-1)+3):=by dsimp [k,HeaderReadableLink1397.elapsed] at *;omega
    rw [show j=HeaderCursorLink1389.elapsed q+k by dsimp [k];omega,iterate_add,HeaderReadableLink1397.linked_prefix D q T hT]
    change (iterate (step .search (some (branchCode HeaderCursorLink1389.code DispatchReaderLink1397.code 0 9)) F)
      (shiftConfig HeaderCursorLink1389.code.q (HeaderReadableLink1397.data q T)) k).state<29
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ HeaderCursorLink1389.legal DispatchReaderLink1397.legal (HeaderReadableLink1397.ready_inv D q T)]
    have hw:=SuffixReader1389.width_le q
    have ho:(List.replicate (width q) true).length≤HeaderCursorLink1389.elapsed q:=by simpa using HeaderReadableLink1397.width_le_elapsed q
    have hs:=dispatch_live (HeaderReadableLink1397.mir q) D q T (HeaderCursorLink1389.elapsed q) k _ (by omega) ho hk
    change (iterate (step .search (some DispatchReaderLink1397.code) F) (HeaderReadableLink1397.data q T) k).state<8 at hs
    change 21+(iterate (step .search (some DispatchReaderLink1397.code) F) (HeaderReadableLink1397.data q T) k).state<29
    omega

#print axioms readers_live
#print axioms dispatch_live
#print axioms live
end ATG.PaperII.ReadableLive1430
