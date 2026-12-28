import RawRewind
import HeaderReadableLink
/-! Conservative exact polynomial physical time/capacity budget of the
verified width/mode stages; no claimed full serializer integration. -/
namespace ATG.PaperII.ResourceBudget1422
open PaperI.Native
open ATG.PaperII.PulseLive1413 (carryLen next wraps)
open ATG.PaperII.ModeRun1413 (scanTime extraTime extraWord)
open ATG.PaperII.RowPadNative1333 (widenPad)

theorem scan_bound (n:Nat) (bs:Bits):scanTime n bs≤n*(2*bs.length+4):=by
  induction n generalizing bs with
  | zero=>simp [scanTime]
  | succ n ih=>
    have h:=ih (next bs)
    rw [PulseLive1413.next_length] at h
    have hc:=PulseLive1413.carry_bound bs
    rw [scanTime,Nat.add_mul]
    omega

theorem extra_bound (l:Nat) (bs:Bits):extraTime l bs≤l*(2*bs.length+3):=by
  induction l generalizing bs with
  | zero=>simp [extraTime]
  | succ l ih=>
    have h:=ih (next bs)
    rw [PulseLive1413.next_length] at h
    have hc:=PulseLive1413.carry_bound bs
    rw [extraTime,Nat.add_mul]
    split <;> omega

theorem extra_length (l:Nat) (bs:Bits):(extraWord l bs).length=bs.length:=by
  induction l generalizing bs with
  | zero=>rfl
  | succ l ih=>rw [extraWord];split <;> simp [PulseLive1413.next_length,ih]

theorem final_width (q:Nat):(extraWord 3 (ModeRun1413.afterQ q)).length=width q:=by rw [extra_length,ModeRun1413.afterQ_length]

theorem width_capacity (q:Nat):width q+1≤q+2:=by have h:=SuffixReader1389.width_le q;omega

theorem mode_bound (q:Nat):ModeRun1413.elapsed q≤q*(2*width q+4)+3*(2*width q+3)+1:=by
  unfold ModeRun1413.elapsed ModeRun1413.rawTime
  have h1:=scan_bound q (List.replicate (width q) false)
  rw [List.length_replicate] at h1
  have h2:=extra_bound 3 (ModeRun1413.afterQ q)
  rw [ModeRun1413.afterQ_length] at h2
  omega

/-- Sum of the exact verified stage lengths, not a claim that their
remaining unverified orientation/cleanup branch junction is free. -/
def stageSum (q:Nat):Nat:=HeaderReadableLink1397.elapsed q+(q+3+ModeRun1413.elapsed q)+(2*width q+4)

theorem stage_bound (q:Nat):stageSum q≤q*(2*width q+4)+17*q+8*width q+41:=by
  have h1:=HeaderReadableLink1397.elapsed_linear q
  have h2:=mode_bound q
  unfold stageSum
  omega

#print axioms stage_bound
#print axioms final_width
end ATG.PaperII.ResourceBudget1422
