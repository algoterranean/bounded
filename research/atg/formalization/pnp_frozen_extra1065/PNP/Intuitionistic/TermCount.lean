import PNP.Intuitionistic.TermGuard
import PNP.Intuitionistic.TermAdvance
import PNP.TM.FramedOuterIncrement

/-! Read one complete source term and increment an exterior alternative count.
The 36-state machine skips literal indices using their frozen tags, restores
and consumes the term's `00`, and preserves the selector base and all output.
-/

namespace PNP.Intuitionistic.SATArithmetic.TermCount

open PNP.Strings PNP.TM PNP.TM.SegmentScan PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def scan : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero => ⟨.running 1, .zero, .right⟩
    | 0, .one => ⟨.running 2, .one, .right⟩
    | 1, .zero => ⟨.halted .accept, .zero, .left⟩
    | 1, .one => ⟨.running 3, .one, .right⟩
    | 2, .zero => ⟨.running 3, .zero, .right⟩
    | 3, .one => ⟨.running 3, .one, .right⟩
    | 3, .zero => ⟨.running 0, .zero, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem scan_literal (l : CNF.Literal) (rest left : List Symbol) :
    steps scan ⟨.running scan.start, fromRight left ((CNFEncoding.literal l).map bitToSymbol ++ rest)⟩
      (l.index + 3) = ⟨.running scan.start, fromRight (((CNFEncoding.literal l).map bitToSymbol).reverse ++ left) rest⟩ := by
  rcases l with ⟨index, positive⟩
  have hs : steps scan ⟨.running scan.start, fromRight left
      (bitToSymbol (!positive) :: bitToSymbol positive :: (List.replicate index .one ++ .zero :: rest))⟩ 2 =
      ⟨.running 3, fromRight (bitToSymbol positive :: bitToSymbol (!positive) :: left)
        (List.replicate index .one ++ .zero :: rest)⟩ := by cases positive <;> rfl
  have hw := scan_right scan 3 id (List.replicate index .one)
    (bitToSymbol positive :: bitToSymbol (!positive) :: left) (.zero :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hw
  have hh := step_right scan 3 .zero .zero (.running scan.start)
    (List.replicate index .one ++ bitToSymbol positive :: bitToSymbol (!positive) :: left) rest rfl
  have ht := chain (chain hs hw) (k := 1) hh
  have he : 2 + index + 1 = index + 3 := by omega
  rw [he] at ht
  cases positive <;> simpa [CNFEncoding.literal, VerifierToken.tag, PrefixCode.encodeNat,
    bitToSymbol, List.map_replicate, List.reverse_append, List.reverse_replicate, List.append_assoc] using ht

theorem scan_run (term : LocalConstraints.Term) (rest left : List Symbol) :
    steps scan ⟨.running scan.start,
      fromRight left ((CNFEncoding.literals term).map bitToSymbol ++ .zero :: .zero :: rest)⟩
      (TermGuard.sourceLength term + 2) =
      ⟨.halted .accept, fromRight (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) (.zero :: .zero :: rest)⟩ := by
  induction term generalizing left with
  | nil => rfl
  | cons l term ih =>
      have ht := chain (scan_literal l ((CNFEncoding.literals term).map bitToSymbol ++ .zero :: .zero :: rest) left)
        (ih (((CNFEncoding.literal l).map bitToSymbol).reverse ++ left))
      simpa [TermGuard.sourceLength, CNFEncoding.literals, CNFEncoding.literal_length, List.map_append,
        List.reverse_append, List.append_assoc, Nat.add_assoc] using ht

def incrementTail : TM 27 := seq FramedOuterIncrement.machine BinarySpan.outward
def increment : TM 29 := seq BinarySpan.inward incrementTail
def delimiterTail : TM 31 := seq increment TermAdvance.unmark
def delimiter : TM 32 := seq TermAdvance.mark delimiterTail
def machine : TM 36 := seq scan delimiter

def delimiterRuntime (remaining count base written : Nat) : Nat :=
  FramedOuterIncrement.runtime count base written + 2 * remaining + 9

theorem delimiter_run (unread : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ delimiterRuntime unread.length count base word.length ∧
      steps delimiter ⟨.running delimiter.start, StreamGuard.cursor ([false, false] ++ unread) count base word (spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor unread (count + 1) base word spare (.zero :: .zero :: left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := FramedOuterIncrement.run count base word spare (BinarySpan.frame (false :: unread) left) right
  obtain ⟨b, hb, hu⟩ := seq_bounded_runs FramedOuterIncrement.machine BinarySpan.outward _ _ _ a (unread.length + 3) .accept ht
    (BinarySpan.outward_run (false :: unread) (StreamGuard.registers (count + 1) base word spare right) left)
  obtain ⟨c, hc, hv⟩ := seq_bounded_runs BinarySpan.inward incrementTail _ _ _ (unread.length + 3) b .accept
    (BinarySpan.inward_run (false :: unread) (StreamGuard.registers count base word (spare + 1) right) left) hu
  obtain ⟨d, hd, hw⟩ := seq_bounded_runs increment TermAdvance.unmark _ _ _ c 2 .accept hv
    (TermAdvance.unmark_run unread (count + 1) base word spare left right)
  have hm : steps TermAdvance.mark ⟨.running TermAdvance.mark.start,
      StreamGuard.cursor ([false, false] ++ unread) count base word (spare + 1) left right⟩ 1 =
      ⟨.halted .accept, BinarySpan.tape (false :: unread) (StreamGuard.registers count base word (spare + 1) right) left⟩ := rfl
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs TermAdvance.mark delimiterTail _ _ _ 1 d .accept hm hw
  exact ⟨k, by simp only [delimiterRuntime]; omega, hr⟩

def runtime (term : LocalConstraints.Term) (remaining count base written : Nat) : Nat :=
  TermGuard.sourceLength term + 2 + delimiterRuntime remaining count base written

theorem run (term : LocalConstraints.Term) (unread : BitString) (count base : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime term unread.length count base word.length ∧
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) count base word (spare + 1) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor unread (count + 1) base word spare
          (((CNFEncoding.literals term ++ [false, false]).map bitToSymbol).reverse ++ left) right⟩ := by
  have hs := scan_run term (unread.map bitToSymbol ++ .mark :: StreamGuard.registers count base word (spare + 1) right) left
  obtain ⟨a, ha, ht⟩ := delimiter_run unread count base word spare (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) right
  have hs' : steps scan ⟨.running scan.start,
      StreamGuard.cursor (CNFEncoding.literals term ++ [false, false] ++ unread) count base word (spare + 1) left right⟩
      (TermGuard.sourceLength term + 2) =
      ⟨.halted .accept, StreamGuard.cursor ([false, false] ++ unread) count base word (spare + 1)
        (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) right⟩ := by
    simpa [StreamGuard.cursor, List.map_append, List.append_assoc, bitToSymbol] using hs
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs scan delimiter _ _ _ (TermGuard.sourceLength term + 2) a .accept hs' ht
  refine ⟨k, by simp only [runtime]; omega, ?_⟩
  simpa [List.map_append, List.reverse_append, List.append_assoc, bitToSymbol] using hr

end PNP.Intuitionistic.SATArithmetic.TermCount
