import ModeLive
import ModeCleanup
import ResourceBudget
/-! Actual combined body-cursor mode source with true/false mode cleanup
branches. The mode survives as a physical auxiliary cell, not a reset
external flag. -/
namespace ATG.PaperII.ModeCleanLink1422
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
open ATG.PaperII.PulseArithmetic1405 (cell)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def cleanup (mir:Bool):Code:=branchCode (ModeCleanup1422.code mir false) (ModeCleanup1422.code mir true) 4 5

def code (mir:Bool):Code:=branchCode (RawRewind1413.joined mir) (cleanup mir) 0 4

theorem cleanup_legal (mir:Bool):Legal .search (cleanup mir):=branch_legal _ _ _ _ (ModeCleanup1422.legal _ _) (ModeCleanup1422.legal _ _) (by change 4≤5;decide) (by change 5≤5;decide)

theorem legal (mir:Bool):Legal .search (code mir):=branch_legal _ _ _ _ (RawRewind1413.joined_legal mir) (cleanup_legal mir) (by change 0≤9;decide) (by change 4≤9;decide)

theorem parse (mir:Bool):parseMarked .search (markedCode .search (code mir))=some (code mir):=serialize_exact _ _ (legal mir)

theorem ready_mode (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (RawRewind1413.joined mir)) F T i (BinaryPulse1405.C mir T 0 h 0 (cell bs) o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=RawPulseDriver1413.ready mir F T h i bs o hh ho
  exact ⟨by rw [PulseLive1413.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_cleanup (mir mode:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (ModeCleanup1422.code mir mode)) F T i (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=RawPulseDriver1413.ready mir F T h i bs o hh ho
  exact ⟨by rw [ModeCleanup1422.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_combined (mir mode:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (cleanup mir)) F T i (shiftConfig (if mode then 4 else 0) (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready_cleanup mir mode F T h i bs o hh ho
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  change (if mode then 4 else 0)+(ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o).state≤9
  rw [ModeCleanup1422.state_of]
  cases mode <;> decide

theorem clean_run (mir mode:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some (cleanup mir)) F) (shiftConfig (if mode then 4 else 0) (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)) (2*bs.length+4)=
      shiftConfig 4 (ModeCleanup1422.C mir T 4 h 0 0 (countCell bs.length) (ModeCleanup1422.aux mode) o):=by
  cases mode
  · rw [show shiftConfig (if false=true then 4 else 0) (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)=ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o by simp [shiftConfig]]
    change iterate (step .search (some (branchCode (ModeCleanup1422.code mir false) (ModeCleanup1422.code mir true) 4 5)) F)
      (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o) (2*bs.length+4)=_
    rw [prefix_iter _ _ _ _ _ _ T i _ (ModeCleanup1422.legal _ _) (ready_cleanup mir false F T h i bs o hh ho) (by rw [ModeCleanup1422.state_of];change 0<4;decide)
      (fun j hj=>ModeCleanup1422.live mir false F T h j bs o hT hh hj),ModeCleanup1422.run mir false F T h bs o hT hh]
    cases mir <;> rfl
  · change iterate (step .search (some (branchCode (ModeCleanup1422.code mir false) (ModeCleanup1422.code mir true) 4 5)) F)
      (shiftConfig (ModeCleanup1422.code mir false).q (ModeCleanup1422.C mir T 0 h 0 0 (cell bs) (countCell 1) o)) (2*bs.length+4)=_
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ModeCleanup1422.legal _ _) (ModeCleanup1422.legal _ _) (ready_cleanup mir true F T h i bs o hh ho),ModeCleanup1422.run mir true F T h bs o hT hh]
    rfl

def afterMode (q:Nat):Bits:=ModeRun1413.extraWord 3 (ModeRun1413.afterQ q)

def modeTime (q:Nat):Nat:=q+3+ModeRun1413.elapsed q

def modeBit (q:Nat):Bool:=ATG.PaperII.RowPadNative1333.widenPad q

theorem linked_prefix (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some (code mir)) (widthHeader q++D)) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) (modeTime q)=
      shiftConfig 18 (shiftConfig (if modeBit q then 4 else 0) (ModeCleanup1422.C mir T 0 (q+2) 0 0 (cell (afterMode q)) (countCell 1) o)):=by
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  unfold code modeTime
  rw [prefix_iter _ _ _ _ _ _ T i _ (RawRewind1413.joined_legal mir) (ready_mode mir _ T _ i _ o hh ho)
    (by rw [PulseLive1413.state_of];change 0<18;decide) (fun j hj=>ModeLive1422.joined_live mir D q T i j o hT ho hj),RawRewind1413.joined_run mir D q T i o hq hT ho]
  unfold modeBit afterMode
  cases he:ATG.PaperII.RowPadNative1333.widenPad q <;> cases mir <;> rfl

def elapsed (q:Nat):Nat:=modeTime q+(2*width q+4)

theorem run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some (code mir)) (widthHeader q++D)) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) (elapsed q)=
      shiftConfig 22 (ModeCleanup1422.C mir T 4 (q+2) 0 0 (countCell (width q)) (ModeCleanup1422.aux (modeBit q)) o):=by
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hw:(afterMode q).length=width q:=ResourceBudget1422.final_width q
  have hT':(afterMode q).length+1≤T:=by rw [hw];exact hT
  rw [elapsed,iterate_add,linked_prefix mir D q T i o hq hT ho]
  change iterate (step .search (some (branchCode (RawRewind1413.joined mir) (cleanup mir) 0 4)) (widthHeader q++D))
    (shiftConfig (RawRewind1413.joined mir).q (shiftConfig (if modeBit q then 4 else 0) (ModeCleanup1422.C mir T 0 (q+2) 0 0 (cell (afterMode q)) (countCell 1) o))) (2*width q+4)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ (RawRewind1413.joined_legal mir) (cleanup_legal mir) (ready_combined mir (modeBit q) _ T _ i _ o hh ho),←hw,clean_run mir (modeBit q) _ T _ i (afterMode q) o hT' hh ho,hw]
  simp [shiftConfig,RawRewind1413.joined,RawRewind1413.code,RawPulseDriver1413.code,branchCode] <;> omega

def control (mir:Bool) (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some (code mir)) (widthHeader q++D)) (BinaryPulse1405.C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) (List.replicate (width q) true)) (elapsed q)=
    shiftConfig 22 (ModeCleanup1422.C mir T 4 (q+2) 0 0 (countCell (width q)) (ModeCleanup1422.aux (modeBit q)) (List.replicate (width q) true)))
example:control false 1 3 []=true:=by native_decide
example:control false 3 5 [false,true]=true:=by native_decide
example:control false 5 7 []=true:=by native_decide
example:control false 6 8 [true]=true:=by native_decide
example:control true 1 3 []=true:=by native_decide
example:control true 3 5 [false,true]=true:=by native_decide
example:control true 5 7 []=true:=by native_decide
example:control true 6 8 [true]=true:=by native_decide
#print axioms legal
#print axioms run
#print axioms linked_prefix
end ATG.PaperII.ModeCleanLink1422
