import PNP.Intuitionistic.CountedConstraintWriter
import PNP.TM.FramedZeroSwap

/-! Consume `11` and prepare the workspace for another constraint. The
selector/destination pair (base,0) becomes the count/base pair (0,base).
The 12-state machine preserves all source and output bits and uses no space. -/

namespace PNP.Intuitionistic.SATArithmetic.ConstraintAdvance

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput

def mark : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .one => ⟨.halted .accept, .mark, .stay⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def unmark : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .one, .right⟩
    | 1, .one => ⟨.halted .accept, .one, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def workTail : TM 7 := seq FramedZeroSwap.machine BinarySpan.outward
def work : TM 9 := seq BinarySpan.inward workTail
def tail : TM 11 := seq work unmark
def machine : TM 12 := seq mark tail

theorem unmark_run (unread : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps unmark ⟨.running unmark.start,
      BinarySpan.tape (true :: unread) (StreamGuard.registers 0 base word capacity right) left⟩ 2 =
      ⟨.halted .accept, StreamGuard.cursor unread 0 base word capacity (.one :: .one :: left) right⟩ := by
  let rest := unread.map bitToSymbol ++ .mark :: StreamGuard.registers 0 base word capacity right
  have hs := step_right unmark 0 .mark .one (.running 1) left (.one :: rest) rfl
  have ht := step_right unmark 1 .one .one (.halted .accept) (.one :: left) rest rfl
  exact chain (j := 1) hs (k := 1) ht

def runtime (remaining base : Nat) : Nat := 2 * remaining + 2 * base + 12

theorem run (unread : BitString) (base : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime unread.length base ∧
      steps machine ⟨.running machine.start, StreamGuard.cursor ([true, true] ++ unread) base 0 word capacity left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor unread 0 base word capacity (.one :: .one :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedZeroSwap.run base word capacity (BinarySpan.frame (true :: unread) left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedZeroSwap.machine BinarySpan.outward _ _ _ a (unread.length + 3) .accept ht
    (BinarySpan.outward_run (true :: unread) (StreamGuard.registers 0 base word capacity right) left)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs BinarySpan.inward workTail _ _ _ (unread.length + 3) b .accept
    (BinarySpan.inward_run (true :: unread) (StreamGuard.registers base 0 word capacity right) left) hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs work unmark _ _ _ c 2 .accept hv (unmark_run unread base word capacity left right)
  have hm : steps mark ⟨.running mark.start, StreamGuard.cursor ([true, true] ++ unread) base 0 word capacity left right⟩ 1 =
      ⟨.halted .accept, BinarySpan.tape (true :: unread) (StreamGuard.registers base 0 word capacity right) left⟩ := rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs mark tail _ _ _ 1 d .accept hm hw
  exact ⟨k, by simp only [runtime]; omega, hr⟩

end PNP.Intuitionistic.SATArithmetic.ConstraintAdvance
