import PNP.Intuitionistic.StreamGuard
import PNP.TM.SelectorAdvance

/-! Consume a term's `00`, advance its selector, and clear the destination.
The 39-state machine temporarily marks the first zero, crosses the following
binary source, updates the workspace, returns, restores both delimiter bits
and advances to the next source tag. Every unread bit and output bit survives. -/

namespace PNP.Intuitionistic.SATArithmetic.TermAdvance

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity

def mark : TM 1 where
  start := 0
  transition := fun _ s => match s with
    | .zero => ⟨.halted .accept, .mark, .stay⟩
    | _ => ⟨.halted .reject, s, .stay⟩

def unmark : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .zero, .right⟩
    | 1, .zero => ⟨.halted .accept, .zero, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

def workTail : TM 34 := seq SelectorAdvance.machine BinarySpan.outward
def work : TM 36 := seq BinarySpan.inward workTail
def tail : TM 38 := seq work unmark
def machine : TM 39 := seq mark tail

theorem unmark_run (unread : BitString) (selector old : Nat) (word : BitString)
    (capacity : Nat) (left right : List Symbol) :
    steps unmark ⟨.running unmark.start,
      BinarySpan.tape (false :: unread) (StreamGuard.registers selector old word capacity right) left⟩ 2 =
      ⟨.halted .accept, StreamGuard.cursor unread selector old word capacity (.zero :: .zero :: left) right⟩ := by
  let rest := unread.map bitToSymbol ++ .mark :: StreamGuard.registers selector old word capacity right
  have hs := step_right unmark 0 .mark .zero (.running 1) left (.zero :: rest) rfl
  have ht := step_right unmark 1 .zero .zero (.halted .accept) (.zero :: left) rest rfl
  exact chain (j := 1) hs (k := 1) ht

def runtime (remaining selector old written : Nat) : Nat :=
  SelectorAdvance.runtime selector old written + 2 * remaining + 9

theorem run (unread : BitString) (selector old : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime unread.length selector old word.length ∧
      steps machine ⟨.running machine.start, StreamGuard.cursor ([false, false] ++ unread) selector old word (spare + 2) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor unread (selector + 1) 0 word (spare + old + 1) (.zero :: .zero :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := SelectorAdvance.run selector old word spare (BinarySpan.frame (false :: unread) left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs SelectorAdvance.machine BinarySpan.outward _ _ _ a (unread.length + 3) .accept ht
    (BinarySpan.outward_run (false :: unread) (StreamGuard.registers (selector + 1) 0 word (spare + old + 1) right) left)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs BinarySpan.inward workTail _ _ _ (unread.length + 3) b .accept
    (BinarySpan.inward_run (false :: unread) (StreamGuard.registers selector old word (spare + 2) right) left) hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs work unmark _ _ _ c 2 .accept hv
    (unmark_run unread (selector + 1) 0 word (spare + old + 1) left right)
  have hmark : steps mark ⟨.running mark.start,
      StreamGuard.cursor ([false, false] ++ unread) selector old word (spare + 2) left right⟩ 1 =
      ⟨.halted .accept, BinarySpan.tape (false :: unread) (StreamGuard.registers selector old word (spare + 2) right) left⟩ := rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs mark tail _ _ _ 1 d .accept hmark hw
  exact ⟨k, by simp only [runtime]; omega, hr⟩

def polynomial : Polynomial := [29, 19, 4]

theorem polynomial_eval (n : Nat) : polynomial.eval n = 4 * n * n + 19 * n + 29 := by
  simp [polynomial, Polynomial.eval, Nat.mul_add, Nat.mul_comm, Nat.add_comm]

theorem runtime_le (remaining selector old written n : Nat) (h : remaining + selector + old + written ≤ n) :
    runtime remaining selector old written ≤ polynomial.eval n := by
  have hr := SelectorAdvance.runtime_le selector old written n (by omega)
  rw [SelectorAdvance.polynomial_eval] at hr
  rw [runtime, polynomial_eval]
  omega

end PNP.Intuitionistic.SATArithmetic.TermAdvance
