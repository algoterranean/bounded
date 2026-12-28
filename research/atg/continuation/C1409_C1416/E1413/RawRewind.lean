import ModeRun
import DispatchReaderLink
/-! Real input-head rewind from old body to physical origin, then one
step right to first old header bit. Both work tapes and output untouched.
Link this prefix to the fixed actual q+3 pulse mode controller. -/
namespace ATG.PaperII.RawRewind1413
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (C)
open ATG.PaperII.PulseArithmetic1405 (cell)
open ATG.PaperII.StatusStrip1308 (put_same iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal suffix_iteration)
set_option linter.unusedSimpArgs false

def row (a u v:Nat):Row:=if a=0 then ⟨1,[u,v,2,1,1,0]⟩ else ⟨0,[u,v,0,1,1,0]⟩
def code:Code:=⟨1,(List.range 36).map (fun j=>row (j/9) (j%9/3) (j%3))⟩

theorem legal:Legal .search code:=by
  refine ⟨by decide,by decide,?_⟩
  have h:code.rows.all (rowOK .search 1)=true:=by decide
  exact List.all_eq_true.mp h

theorem actual (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits):
    actualRule .search code F (C mir T 0 h 0 (cell bs) o)=row (inputSymbol F h) 2 2:=by
  have hc:cell bs 0=2:=by simp [cell]
  have hscan:scannedWork .search (C mir T 0 h 0 (cell bs) o)=[2,2]:=by
    cases mir
    · change scannedWork .search (ATG.PaperII.UnaryHalve1349.cfg T 0 h 0 0 (cell bs) (countCell 1))=[2,2]
      rw [ATG.PaperII.UnaryHalve1349.scanned _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),hc];rfl
    · change scannedWork .search (ATG.PaperII.UnaryHalve1349.cfg T 0 h 0 0 (countCell 1) (cell bs))=[2,2]
      rw [ATG.PaperII.UnaryHalve1349.scanned _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),hc];rfl
  unfold actualRule
  rw [hscan]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (C mir T 0 h 0 (cell bs) o).state
    (inputSymbol F (C mir T 0 h 0 (cell bs) o).inputHead) [2,2]=inputSymbol F h*9+8:=by cases mir <;> simp [C,ATG.PaperII.ThresholdNative1365.orient,ATG.PaperII.CountedCycle1381.out,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.UnaryHalve1349.flipCfg,rowIndex,scanCode,search_scans] <;> omega
  rw [he]
  have hb:inputSymbol F h*9+8<36:=by omega
  have ha:(inputSymbol F h*9+8)/9=inputSymbol F h:=by omega
  have hu:(inputSymbol F h*9+8)%9/3=2:=by omega
  have hv:(inputSymbol F h*9+8)%3=2:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,ha,hu,hv]

theorem symbol_origin (F:Bits) (h:Nat) :inputSymbol F h=0 ↔ h=0:=by
  unfold inputSymbol
  by_cases h0:h=0
  · simp [h0]
  · simp [h0];split <;> simp

theorem back (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hp:0<h) (hh:h≤F.length+1):
    step .search (some code) F (C mir T 0 h 0 (cell bs) o)=C mir T 0 (h-1) 0 (cell bs) o:=by
  rw [step,if_pos (by rw [PulseLive1413.state_of];change 0<1;decide),actual mir F T h bs o]
  have ha:inputSymbol F h≠0:=by rw [ne_eq,symbol_origin];omega
  have hc:cell bs 0=2:=by simp [cell]
  have hv:countCell 1 0=2:=rfl
  have hs:row (inputSymbol F h) 2 2=⟨0,[cell bs 0,countCell 1 0,0,1,1,0]⟩:=by simp [row,ha,hc,hv]
  unfold C
  rw [hs]
  have he:(if mir then ATG.PaperII.UnaryHalve1349.flipRow ⟨0,[cell bs 0,countCell 1 0,0,1,1,0]⟩ else ⟨0,[cell bs 0,countCell 1 0,0,1,1,0]⟩)=⟨0,[cell bs 0,countCell 1 0,0,1,1,0]⟩:=by rw [hc,hv];cases mir <;> rfl
  rw [←he,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem rewind_all (mir:Bool) (F:Bits) (T h k:Nat) (bs o:Bits) (hk:k≤h) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (C mir T 0 h 0 (cell bs) o) k=C mir T 0 (h-k) 0 (cell bs) o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),back mir F T (h-k) bs o (by omega) (by omega)];congr 1

theorem finish (mir:Bool) (F:Bits) (T:Nat) (bs o:Bits):
    step .search (some code) F (C mir T 0 0 0 (cell bs) o)=C mir T 1 1 0 (cell bs) o:=by
  rw [step,if_pos (by rw [PulseLive1413.state_of];change 0<1;decide),actual mir F T 0 bs o]
  have hc:cell bs 0=2:=by simp [cell]
  have hv:countCell 1 0=2:=rfl
  have hs:row (inputSymbol F 0) 2 2=⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩:=by rw [hc,hv];rfl
  unfold C
  rw [hs]
  have he:(if mir then ATG.PaperII.UnaryHalve1349.flipRow ⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩ else ⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩)=⟨1,[cell bs 0,countCell 1 0,2,1,1,0]⟩:=by rw [hc,hv];cases mir <;> rfl
  rw [←he,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead]

theorem run (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (C mir T 0 h 0 (cell bs) o) (h+1)=C mir T 1 1 0 (cell bs) o:=by
  rw [iterate,rewind_all mir F T h h bs o (Nat.le_refl _) hh,Nat.sub_self,finish mir F T bs o]

theorem live (mir:Bool) (F:Bits) (T h j:Nat) (bs o:Bits) (hh:h≤F.length+1) (hj:j<h+1):
    (iterate (step .search (some code) F) (C mir T 0 h 0 (cell bs) o) j).state<1:=by
  rw [rewind_all mir F T h j bs o (by omega) hh,PulseLive1413.state_of];decide

def joined (mir:Bool):Code:=branchCode code (RawPulseDriver1413.code mir) 0 18

theorem joined_legal (mir:Bool):Legal .search (joined mir):=branch_legal _ _ _ _ legal (RawPulseDriver1413.legal mir) (by change 0≤18;decide) (by change 18≤18;decide)

theorem ready (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some code) F T i (C mir T 0 h 0 (cell bs) o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=RawPulseDriver1413.ready mir F T h i bs o hh ho
  exact ⟨by rw [PulseLive1413.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem ready_driver (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (RawPulseDriver1413.code mir)) F T i (C mir T 0 h 0 (cell bs) o):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=RawPulseDriver1413.ready mir F T h i bs o hh ho
  exact ⟨by rw [PulseLive1413.state_of];exact Nat.zero_le _,h1,h2,h3,h4,h5,h6⟩

theorem linked_prefix (mir:Bool) (F:Bits) (T h i:Nat) (bs o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some (joined mir)) F) (C mir T 0 h 0 (cell bs) o) (h+1)=shiftConfig 1 (C mir T 0 1 0 (cell bs) o):=by
  unfold joined
  rw [ATG.PaperII.DispatchReaderLink1397.prefix_iter _ _ _ _ _ _ T i _ legal (ready mir F T h i bs o hh ho)
    (by rw [PulseLive1413.state_of];decide) (fun j hj=>live mir F T h j bs o hh hj),run mir F T h bs o hh]
  cases mir <;> rfl

/-- Actual mode source from the body cursor and zero binary width. No
assumption that an external actor resets the input cursor. -/
theorem joined_run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hq:0<q) (hT:width q+1≤T) (ho:o.length≤i):
    iterate (step .search (some (joined mir)) (widthHeader q++D)) (C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) o) (q+3+ModeRun1413.elapsed q)=
      shiftConfig 1 (C mir T (if RowPadNative1333.widenPad q then 18 else 17) (q+2) 0 (cell (ModeRun1413.extraWord 3 (ModeRun1413.afterQ q))) o):=by
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have h1:1≤(widthHeader q++D).length+1:=by omega
  rw [show q+3=q+2+1 by omega,iterate_add,linked_prefix mir (widthHeader q++D) T (q+2) i _ o hh ho]
  change iterate (step .search (some (branchCode code (RawPulseDriver1413.code mir) 0 18)) (widthHeader q++D))
    (shiftConfig code.q (C mir T 0 1 0 (cell (List.replicate (width q) false)) o)) (ModeRun1413.elapsed q)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ legal (RawPulseDriver1413.legal mir) (ready_driver mir (widthHeader q++D) T 1 i _ o h1 ho),ModeRun1413.run mir D q T i o hq hT ho]
  rfl

def control (mir:Bool) (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some (joined mir)) (widthHeader q++D))
    (C mir T 0 (q+2) 0 (cell (List.replicate (width q) false)) (List.replicate (width q) true))
    (q+3+ModeRun1413.elapsed q)=
      shiftConfig 1 (C mir T (if RowPadNative1333.widenPad q then 18 else 17) (q+2) 0
        (cell (ModeRun1413.extraWord 3 (ModeRun1413.afterQ q))) (List.replicate (width q) true)))
example:control false 1 3 []=true:=by native_decide
example:control false 2 4 [true,false]=true:=by native_decide
example:control false 3 5 [false,true]=true:=by native_decide
example:control false 5 7 []=true:=by native_decide
example:control false 6 8 [true]=true:=by native_decide
example:control true 1 3 []=true:=by native_decide
example:control true 2 4 [true,false]=true:=by native_decide
example:control true 3 5 [false,true]=true:=by native_decide
example:control true 5 7 []=true:=by native_decide
example:control true 6 8 [true]=true:=by native_decide
#print axioms joined_legal
#print axioms run
#print axioms linked_prefix
#print axioms joined_run
end ATG.PaperII.RawRewind1413
