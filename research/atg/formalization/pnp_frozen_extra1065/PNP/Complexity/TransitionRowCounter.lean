import PNP.Complexity.TransitionRowNavigation
import PNP.TM.OuterCounter
import PNP.TM.AfterExit

/-! Consume a remote row-count cell and restore the actual row suffix before
returning the decision. Accept means "one row may be read"; reject means
"the counter was already empty" on this prepared layout. -/

namespace PNP.Complexity.TransitionRowCounter

open PNP.Strings PNP.TM
open TransitionRowNavigation (protectedFrame returnTail)

def layout (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) : Tape :=
  GapValidatedList.resumeTape bound gap input (protectedFrame word (OuterCounter.frame used remaining older))

def remoteTape (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) : Tape :=
  MarkedReturn.outerTape (.mark :: (word ++ [.one])) (OuterCounter.frame used remaining older)
    (returnTail bound gap input)

def nextUsed (used : Nat) : Nat → Nat
  | 0 => used
  | _ + 1 => used + 1

def outcome : Nat → HaltState
  | 0 => .reject
  | _ + 1 => .accept

theorem count_conserved (used remaining : Nat) :
    nextUsed used remaining + (remaining - 1) = used + remaining := by
  cases remaining <;> simp [nextUsed]; omega

theorem remote_run (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) :
    steps OuterCounter.machine ⟨.running OuterCounter.machine.start,
      remoteTape bound gap used remaining input word older⟩ (2 * used + 5) =
      ⟨.halted (outcome remaining), remoteTape bound gap (nextUsed used remaining) (remaining - 1) input word older⟩ := by
  cases remaining with
  | zero => exact OuterCounter.empty_exact used older _
  | succ remaining => exact OuterCounter.consume_exact used remaining older _

def tailMachine : TM 27 := AfterExit.machine OuterCounter.machine TransitionRowNavigation.returnMachine
def machine : TM 40 := seq TransitionRowNavigation.visit tailMachine

theorem run (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hword : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * (bound + gap + word.length + used) + 35 ∧
      steps machine ⟨.running machine.start, layout bound gap used remaining input word older⟩ k =
        ⟨.halted (outcome remaining), layout bound gap (nextUsed used remaining) (remaining - 1) input word older⟩ := by
  obtain ⟨i, hi, ht⟩ := TransitionRowNavigation.visit_run bound gap input word
    (OuterCounter.frame used remaining older) hb hword
  obtain ⟨j, hj, hu⟩ := TransitionRowNavigation.return_run bound gap input word
    (OuterCounter.frame (nextUsed used remaining) (remaining - 1) older) hb hword
  obtain ⟨a, ha, hv⟩ := AfterExit.run OuterCounter.machine TransitionRowNavigation.returnMachine
    _ _ _ (2 * used + 5) j (outcome remaining) (remote_run bound gap used remaining input word older) hu
  obtain ⟨k, hk, hw⟩ := seq_bounded_runs TransitionRowNavigation.visit tailMachine _ _ _ i a
    (outcome remaining) ht hv
  exact ⟨k, by omega, hw⟩

theorem empty_run (bound gap used : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hword : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * (bound + gap + word.length + used) + 35 ∧
      steps machine ⟨.running machine.start, layout bound gap used 0 input word older⟩ k =
        ⟨.halted .reject, layout bound gap used 0 input word older⟩ :=
  run bound gap used 0 input word older hb hword

theorem consume_run (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol)
    (hb : 5 ≤ bound) (hword : FrameRoutes.Safe word) :
    ∃ k, k ≤ 2 * (bound + gap + word.length + used) + 35 ∧
      steps machine ⟨.running machine.start, layout bound gap used (remaining + 1) input word older⟩ k =
        ⟨.halted .accept, layout bound gap (used + 1) remaining input word older⟩ :=
  run bound gap used (remaining + 1) input word older hb hword

theorem layout_keepsFrames (bound gap used remaining : Nat) (input : BitString) (word older : List Symbol) :
    UnaryLookup.KeepsFrames older [] (layout bound gap used remaining input word older) := by
  refine ⟨.mark :: (List.replicate gap .blank ++ List.replicate bound .one ++ .mark ::
    (word ++ [.one] ++ TripleMark.delimiter ++ .zero :: (List.replicate used .zero ++ List.replicate remaining .one))),
    input.map bitToSymbol, ?_, ?_⟩
  · cases input <;> simp [layout, GapValidatedList.resumeTape, protectedFrame, OuterCounter.frame,
      SegmentScan.fromRight, List.append_assoc]
  · cases input <;> rfl

theorem keepsFrames_older (used remaining : Nat) (word older : List Symbol) (tape : Tape)
    (h : UnaryLookup.KeepsFrames (protectedFrame word (OuterCounter.frame used remaining older)) [] tape) :
    UnaryLookup.KeepsFrames older [] tape := by
  obtain ⟨before, after, hl, hr⟩ := h
  refine ⟨before ++ .mark :: (word ++ [.one] ++ TripleMark.delimiter ++ .zero ::
    (List.replicate used .zero ++ List.replicate remaining .one)), after, ?_, hr⟩
  simpa [protectedFrame, OuterCounter.frame, List.append_assoc] using hl

end PNP.Complexity.TransitionRowCounter
