import HeaderWidthMode
/-! Strict live-prefix of the entire actual fixed width+mode compiler,
including detector and both native mode branches. -/
namespace ATG.PaperII.FullLive1430
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
open ATG.PaperII.PulseArithmetic1405 (cell)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option linter.unusedSimpArgs false

theorem modes_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i) (hj:j<ModeCleanLink1422.elapsed q):
    (iterate (step .search (some WidthModeLink1430.modes) (widthHeader q++D))
      (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)) j).state<52:=by
  let F:=widthHeader q++D
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  cases mir
  · rw [show shiftConfig (if false=true then 26 else 0) (BinaryPulse1405.C false T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)=BinaryPulse1405.C false T 0 (q+2) 0 (cell (List.replicate (width q) false)) o by simp [shiftConfig]]
    change (iterate (step .search (some (branchCode (ModeCleanLink1422.code false) (ModeCleanLink1422.code true) 26 27)) F)
      (BinaryPulse1405.C false T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) j).state<52
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeCleanLink1422.legal _) (WidthModeLink1430.ready_full false F T _ i _ o hh ho) (by rw [PulseLive1413.state_of];change 0<26;decide)
      (fun k hk=>CleanModeLive1430.live false D q T i k o hq hT ho (by omega))]
    have hs:=CleanModeLive1430.live false D q T i j o hq hT ho hj
    change (iterate _ _ j).state<(ModeCleanLink1422.code false).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<26 at hs
    omega
  · change (iterate (step .search (some (branchCode (ModeCleanLink1422.code false) (ModeCleanLink1422.code true) 26 27)) F)
      (shiftConfig (ModeCleanLink1422.code false).q (BinaryPulse1405.C true T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)) j).state<52
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeCleanLink1422.legal _) (ModeCleanLink1422.legal _) (WidthModeLink1430.ready_full true F T _ i _ o hh ho)]
    have hs:=CleanModeLive1430.live true D q T i j o hq hT ho hj
    change 26+(iterate (step .search (some (ModeCleanLink1422.code true)) F) (BinaryPulse1405.C true T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) j).state<52
    change (iterate (step .search (some (ModeCleanLink1422.code true)) F) (BinaryPulse1405.C true T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) j).state<26 at hs
    omega

theorem dispatch_live (mir:Bool) (D:Bits) (q T i j:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i) (hj:j<WidthModeLink1430.elapsed q):
    (iterate (step .search (some WidthModeLink1430.code) (widthHeader q++D))
      (WidthOrientation1430.C mir T 0 (q+2) 0 (width q) o) j).state<57:=by
  let F:=widthHeader q++D
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  have hw:=WidthOrientation1430.width_two q hq
  by_cases h:j<4
  · change (iterate (step .search (some (branchCode WidthOrientation1430.code WidthModeLink1430.modes 0 26)) F) (WidthOrientation1430.C mir T 0 (q+2) 0 (width q) o) j).state<57
    rw [prefix_iter _ _ _ _ _ _ T i _ WidthOrientation1430.legal (WidthModeLink1430.ready_dispatch mir F T _ _ i o hh ho) (by rw [WidthOrientation1430.state_of];decide)
      (fun k hk=>WidthOrientation1430.live mir F T _ _ k o hw (by omega) hh (by omega))]
    have hs:=WidthOrientation1430.live mir F T (q+2) (width q) j o hw (by omega) hh h
    change (iterate _ _ j).state<WidthOrientation1430.code.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<5 at hs
    omega
  · let k:=j-4
    have hk:k<ModeCleanLink1422.elapsed q:=by dsimp [k,WidthModeLink1430.elapsed] at *;omega
    rw [show j=4+k by dsimp [k];omega,iterate_add,WidthModeLink1430.dispatch mir F T _ _ i o hw (by omega) hh ho]
    change (iterate (step .search (some (branchCode WidthOrientation1430.code WidthModeLink1430.modes 0 26)) F)
      (shiftConfig WidthOrientation1430.code.q (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o))) k).state<57
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ WidthOrientation1430.legal WidthModeLink1430.modes_legal (WidthModeLink1430.ready_modes mir F T _ _ i o hh ho)]
    have hs:=modes_live mir D q T i k o hq hT ho hk
    change 5+(iterate (step .search (some WidthModeLink1430.modes) F) (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)) k).state<57
    change (iterate (step .search (some WidthModeLink1430.modes) F) (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)) k).state<52 at hs
    omega

theorem live (D:Bits) (q T j:Nat) (hq:0<q) (hT:q+2≤T) (hj:j<HeaderWidthMode1430.elapsed q):
    (iterate (step .search (some HeaderWidthMode1430.code) (widthHeader q++D)) (initial .search (some HeaderWidthMode1430.code) T) j).state<86:=by
  let F:=widthHeader q++D
  let A:=HeaderReadableLink1397.code
  let c:=initial .search (some A) T
  by_cases h:j<HeaderReadableLink1397.elapsed q
  · change (iterate (step .search (some (branchCode A WidthModeLink1430.code 0 58)) F) c j).state<86
    rw [prefix_iter _ _ _ _ _ _ T 0 j HeaderReadableLink1397.legal (initial_inv _ _ _ _) (by change 0<29;decide)
      (fun k hk=>ReadableLive1430.live D q T k hT (by omega))]
    have hs:=ReadableLive1430.live D q T j hT h
    change (iterate (step .search (some A) F) c j).state<A.q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<29 at hs
    omega
  · let k:=j-HeaderReadableLink1397.elapsed q
    have hk:k<WidthModeLink1430.elapsed q:=by dsimp [k,HeaderWidthMode1430.elapsed] at *;omega
    rw [show j=HeaderReadableLink1397.elapsed q+k by dsimp [k];omega,iterate_add,HeaderWidthMode1430.linked_prefix D q T hT]
    change (iterate (step .search (some (branchCode HeaderReadableLink1397.code WidthModeLink1430.code 0 58)) F)
      (shiftConfig HeaderReadableLink1397.code.q (HeaderWidthMode1430.data q T)) k).state<86
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ HeaderReadableLink1397.legal WidthModeLink1430.legal (HeaderWidthMode1430.ready_inv D q T)]
    have hw:=ResourceBudget1422.width_capacity q
    have ho:(List.replicate (width q) true).length≤HeaderReadableLink1397.elapsed q:=by simpa using HeaderWidthMode1430.width_le_time q
    have hs:=dispatch_live (HeaderWidthMode1430.mir q) D q T (HeaderReadableLink1397.elapsed q) k _ hq (by omega) ho hk
    change (iterate (step .search (some WidthModeLink1430.code) F) (HeaderWidthMode1430.data q T) k).state<57 at hs
    change 29+(iterate (step .search (some WidthModeLink1430.code) F) (HeaderWidthMode1430.data q T) k).state<86
    omega

theorem first (D:Bits) (q T B:Nat) (hq:0<q) (hT:q+2≤T) (hB:HeaderWidthMode1430.elapsed q≤B):
    firstTerminal (step .search (some HeaderWidthMode1430.code) (widthHeader q++D)) HeaderWidthMode1430.code.q (initial .search (some HeaderWidthMode1430.code) T) B=some (HeaderWidthMode1430.elapsed q):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>live D q T j hq hT hj⟩
  rw [HeaderWidthMode1430.run D q T hq hT]
  change 86≤82+(ModeCleanup1422.C (HeaderWidthMode1430.mir q) T 4 (q+2) 0 0 _ _ _).state
  rw [ModeCleanup1422.state_of];decide

#print axioms first
#print axioms live
end ATG.PaperII.FullLive1430
