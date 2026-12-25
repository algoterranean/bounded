import PNP.Intuitionistic.TermGuard
import PNP.Intuitionistic.TermAdvance

/-! A complete term iteration: emit all guards, consume `00`, advance the
selector and reset destination to zero. This is a concrete 290-state machine. -/

namespace PNP.Intuitionistic.SATArithmetic.TermStep

open PNP.Strings PNP.TM PNP.TM.FramedOutput PNP.Complexity PNP.Problems

def machine : TM 290 := seq TermGuard.machine TermAdvance.machine
def encoding (term : LocalConstraints.Term) : BitString := CNFEncoding.literals term ++ [false, false]
def credit (old : Nat) (term : LocalConstraints.Term) : Nat := TermGuard.freed old term + TermGuard.finalIndex old term

def runtime (selector old : Nat) (term : LocalConstraints.Term) (remaining written : Nat) : Nat :=
  TermGuard.runtime selector old term remaining written +
    TermAdvance.runtime remaining selector (TermGuard.finalIndex old term) (written + (TermGuard.output selector term).length)

theorem finalIndex_le (old : Nat) (term : LocalConstraints.Term) :
    TermGuard.finalIndex old term ≤ old + TermGuard.sourceLength term := by
  induction term generalizing old with
  | nil => simp [TermGuard.finalIndex, TermGuard.sourceLength, CNFEncoding.literals]
  | cons l term ih =>
      have h := ih l.index
      rw [TermGuard.finalIndex, TermGuard.sourceLength_cons]
      omega

theorem run (term : LocalConstraints.Term) (unread : BitString) (selector old : Nat) (word : BitString)
    (spare : Nat) (left right : List Symbol) :
    ∃ k, k ≤ runtime selector old term unread.length word.length ∧
      steps machine ⟨.running machine.start,
        StreamGuard.cursor (encoding term ++ unread) selector old word (TermGuard.space selector term + spare + 2) left right⟩ k =
        ⟨.halted .accept, StreamGuard.cursor unread (selector + 1) 0 (word ++ TermGuard.output selector term)
          (spare + credit old term + 1) (((encoding term).map bitToSymbol).reverse ++ left) right⟩ := by
  obtain ⟨a, ha, ht⟩ := TermGuard.run term unread selector old word (spare + 1) left right
  have hc : spare + 1 + TermGuard.freed old term + 1 = spare + TermGuard.freed old term + 2 := by omega
  rw [hc] at ht
  obtain ⟨b, hb, hu⟩ := TermAdvance.run unread selector (TermGuard.finalIndex old term)
    (word ++ TermGuard.output selector term) (spare + TermGuard.freed old term)
    (((CNFEncoding.literals term).map bitToSymbol).reverse ++ left) right
  obtain ⟨k, hk, hr⟩ := seq_bounded_runs TermGuard.machine TermAdvance.machine _ _ _ a b .accept ht hu
  refine ⟨k, ?_, ?_⟩
  · simp only [List.length_append] at hb
    simp only [runtime]
    omega
  · simpa [encoding, credit, List.map_append, List.reverse_append, List.append_assoc, Nat.add_assoc, bitToSymbol] using hr

end PNP.Intuitionistic.SATArithmetic.TermStep
