import ModeCleanLink
/-! Strict preterminal path of actual mode-and-cleanup source. -/
namespace ATG.PaperII.CleanModeLive1430
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.PulseArithmetic1405 (cell)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option linter.unusedSimpArgs false

theorem cleanup_live (mir mode:Bool) (F:Bits) (T h i j:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i) (hj:j<2*bs.length+4):
    (iterate (step .search (some (ModeCleanLink1422.cleanup mir)) F)
      (shiftConfig (if mode then 4 else 0) (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)) j).state<8:=by
  cases mode
  · rw [show shiftConfig (if false=true then 4 else 0) (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)=ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o by simp [shiftConfig]]
    change (iterate (step .search (some (branchCode (ModeCleanup1422.code mir false) (ModeCleanup1422.code mir true) 4 5)) F)
      (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o) j).state<8
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeCleanup1422.legal _ _) (ModeCleanLink1422.ready_cleanup mir false F T h i bs o hh ho) (by rw [ModeCleanup1422.state_of];change 0<4;decide)
      (fun k hk=>ModeCleanup1422.live mir false F T h k bs o hT hh (by omega))]
    have hs:=ModeCleanup1422.live mir false F T h j bs o hT hh hj
    change (iterate _ _ j).state<(ModeCleanup1422.code mir false).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<4 at hs
    omega
  · change (iterate (step .search (some (branchCode (ModeCleanup1422.code mir false) (ModeCleanup1422.code mir true) 4 5)) F)
      (shiftConfig (ModeCleanup1422.code mir false).q (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)) j).state<8
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeCleanup1422.legal _ _) (ModeCleanup1422.legal _ _) (ModeCleanLink1422.ready_cleanup mir true F T h i bs o hh ho)]
    have hs:=ModeCleanup1422.live mir true F T h j bs o hT hh hj
    change 4+(iterate (step .search (some (ModeCleanup1422.code mir true)) F) (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o) j).state<8
    omega

theorem live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i) (hj:j<ModeCleanLink1422.elapsed q):
    (iterate (step .search (some (ModeCleanLink1422.code mir)) (widthHeader q++D)) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) j).state<26:=by
  let F:=widthHeader q++D
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  by_cases h:j<ModeCleanLink1422.modeTime q
  · change (iterate (step .search (some (branchCode (RawRewind1413.joined mir) (ModeCleanLink1422.cleanup mir) 0 4)) F)
      (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) j).state<26
    rw [prefix_iter _ _ _ _ _ _ T i _ (RawRewind1413.joined_legal mir) (ModeCleanLink1422.ready_mode mir F T _ i _ o hh ho)
      (by rw [PulseLive1413.state_of];change 0<18;decide) (fun k hk=>ModeLive1422.joined_live mir D q T i k o hT ho (by dsimp [ModeCleanLink1422.modeTime] at h;omega))]
    have hs:=ModeLive1422.joined_live mir D q T i j o hT ho h
    change (iterate _ _ j).state<(RawRewind1413.joined mir).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<18 at hs
    omega
  · let k:=j-ModeCleanLink1422.modeTime q
    have hk:k<2*width q+4:=by dsimp [k,ModeCleanLink1422.elapsed] at *;omega
    rw [show j=ModeCleanLink1422.modeTime q+k by dsimp [k];omega,iterate_add,ModeCleanLink1422.linked_prefix mir D q T i o hq hT ho]
    let bs:=ModeCleanLink1422.afterMode q
    let m:=ModeCleanLink1422.modeBit q
    have hw:bs.length=width q:=ResourceBudget1422.final_width q
    have hT':bs.length+1≤T:=by rw [hw];exact hT
    change (iterate (step .search (some (branchCode (RawRewind1413.joined mir) (ModeCleanLink1422.cleanup mir) 0 4)) F)
      (shiftConfig (RawRewind1413.joined mir).q (shiftConfig (if m then 4 else 0) (ModeCleanup1422.C mir T 0 (q+2) 0 0 (cell bs) (countCell 1) o))) k).state<26
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (RawRewind1413.joined_legal mir) (ModeCleanLink1422.cleanup_legal mir) (ModeCleanLink1422.ready_combined mir m F T _ i bs o hh ho)]
    have hks:k<2*bs.length+4:=by rw [hw];exact hk
    have hs:=cleanup_live mir m F T (q+2) i k bs o hT' hh ho hks
    change 18+(iterate (step .search (some (ModeCleanLink1422.cleanup mir)) F) (shiftConfig (if m then 4 else 0) (ModeCleanup1422.C mir T 0 (q+2) 0 0 (cell bs) (countCell 1) o)) k).state<26
    omega

#print axioms cleanup_live
#print axioms live
end ATG.PaperII.CleanModeLive1430
