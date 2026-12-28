import WidthOrientation
/-! Native width-orientation dispatch into both actual mode/cleanup
branches. This is one fixed original table, not a meta-level selection. -/
namespace ATG.PaperII.WidthModeLink1430
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.PulseArithmetic1405 (cell)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def modes:Code:=branchCode (ModeCleanLink1422.code false) (ModeCleanLink1422.code true) 26 27

def code:Code:=branchCode WidthOrientation1430.code modes 0 26

theorem modes_legal:Legal .search modes:=branch_legal _ _ _ _ (ModeCleanLink1422.legal _) (ModeCleanLink1422.legal _) (by decide) (by decide)

theorem legal:Legal .search code:=branch_legal _ _ _ _ WidthOrientation1430.legal modes_legal (by decide) (by decide)

theorem ready_dispatch (mir:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some WidthOrientation1430.code) F T i (WidthOrientation1430.C mir T 0 h 0 w o):=by
  rw [WidthOrientation1430.ready_mode]
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ModeCleanLink1422.ready_mode mir F T h i (List.replicate w false) o hh ho
  exact ⟨by rw [PulseLive1413.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_modes (mir:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some modes) F T i (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 h 0 (cell (List.replicate w false)) o)):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ModeCleanLink1422.ready_mode mir F T h i (List.replicate w false) o hh ho
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  change (if mir then 26 else 0)+(BinaryPulse1405.C mir T 0 h 0 (cell (List.replicate w false)) o).state≤53
  rw [PulseLive1413.state_of]
  cases mir <;> decide

theorem dispatch (mir:Bool) (F:Bits) (T h w i:Nat) (o:Bits) (hw:2≤w) (hT:2≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some code) F) (WidthOrientation1430.C mir T 0 h 0 w o) 4=
      shiftConfig 5 (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 h 0 (cell (List.replicate w false)) o)):=by
  unfold code
  rw [prefix_iter _ _ _ _ _ _ T i _ WidthOrientation1430.legal (ready_dispatch mir F T h w i o hh ho) (by rw [WidthOrientation1430.state_of];decide)
    (fun j hj=>WidthOrientation1430.live mir F T h w j o hw hT hh hj),WidthOrientation1430.run mir F T h w o hw hT hh]
  rw [PulseArithmetic1405.cell_zero]
  cases mir <;> rfl

theorem ready_full (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (ModeCleanLink1422.code mir)) F T i (BinaryPulse1405.C mir T 0 h 0 (cell bs) o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ModeCleanLink1422.ready_mode mir F T h i bs o hh ho
  exact ⟨by rw [PulseLive1413.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem modes_run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some modes) (widthHeader q++D))
      (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)) (ModeCleanLink1422.elapsed q)=
      shiftConfig 48 (ModeCleanup1422.C mir T 4 (q+2) 0 0 (countCell (width q)) (ModeCleanup1422.aux (ModeCleanLink1422.modeBit q)) o):=by
  let F:=widthHeader q++D
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  cases mir
  · rw [show shiftConfig (if false=true then 26 else 0) (BinaryPulse1405.C false T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)=BinaryPulse1405.C false T 0 (q+2) 0 (cell (List.replicate (width q) false)) o by simp [shiftConfig]]
    change iterate (step .search (some (branchCode (ModeCleanLink1422.code false) (ModeCleanLink1422.code true) 26 27)) F)
      (BinaryPulse1405.C false T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) (ModeCleanLink1422.elapsed q)=_
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeCleanLink1422.legal _) (ready_full false F T _ i _ o hh ho) (by rw [PulseLive1413.state_of];change 0<26;decide)
      (fun j hj=>CleanModeLive1430.live false D q T i j o hq hT ho hj),ModeCleanLink1422.run false D q T i o hq hT ho]
    rfl
  · change iterate (step .search (some (branchCode (ModeCleanLink1422.code false) (ModeCleanLink1422.code true) 26 27)) F)
      (shiftConfig (ModeCleanLink1422.code false).q (BinaryPulse1405.C true T 0 (q+2) 0 (cell (List.replicate (width q) false)) o)) (ModeCleanLink1422.elapsed q)=_
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeCleanLink1422.legal _) (ModeCleanLink1422.legal _) (ready_full true F T _ i _ o hh ho),ModeCleanLink1422.run true D q T i o hq hT ho]
    simp [shiftConfig,ModeCleanLink1422.code,ModeCleanLink1422.cleanup,ModeCleanup1422.code,RawRewind1413.joined,RawRewind1413.code,RawPulseDriver1413.code,branchCode] <;> omega

def elapsed (q:Nat):Nat:=4+ModeCleanLink1422.elapsed q

theorem run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some code) (widthHeader q++D)) (WidthOrientation1430.C mir T 0 (q+2) 0 (width q) o) (elapsed q)=
      shiftConfig 53 (ModeCleanup1422.C mir T 4 (q+2) 0 0 (countCell (width q)) (ModeCleanup1422.aux (ModeCleanLink1422.modeBit q)) o):=by
  let F:=widthHeader q++D
  have hh:q+2≤F.length+1:=by simp [F,widthHeader]
  have hw:=WidthOrientation1430.width_two q hq
  rw [elapsed,iterate_add,dispatch mir F T _ _ i o hw (by omega) hh ho]
  change iterate (step .search (some (branchCode WidthOrientation1430.code modes 0 26)) F)
    (shiftConfig WidthOrientation1430.code.q (shiftConfig (if mir then 26 else 0) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o))) (ModeCleanLink1422.elapsed q)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ WidthOrientation1430.legal modes_legal (ready_modes mir F T _ _ i o hh ho),modes_run mir D q T i o hq hT ho]
  simp [shiftConfig,WidthOrientation1430.code,ThresholdNative1365.code] <;> omega

#print axioms legal
#print axioms dispatch
#print axioms run
end ATG.PaperII.WidthModeLink1430
