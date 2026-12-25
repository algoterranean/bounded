import PNP.TM.Repeat
import PNP.TM.SegmentScan

/-!
# Insert one unary bound cell before a binary suffix

The cursor is a mark. Replace it by a one and insert a new mark by carrying
the suffix one cell to the right. The suffix is preserved, and the last blank
is explicitly retained for the next call. This allocates from the implicit
blank area; no reserved scratch counter is supplied. All cells left of the
cursor are preserved. The suffix must be binary and end in blank space.
-/

namespace PNP.TM.UnaryGrow

open PNP.Strings SegmentScan

def carryState : Option Bool → Fin 6
  | none => 1
  | some false => 2
  | some true => 3

def carrySymbol : Option Bool → Symbol
  | none => .mark
  | some b => bitToSymbol b

def carryTransition (carry : Option Bool) (s : Symbol) : Transition 6 :=
  match s with
  | .zero => ⟨.running 2, carrySymbol carry, .right⟩
  | .one => ⟨.running 3, carrySymbol carry, .right⟩
  | .blank => ⟨.running 4, carrySymbol carry, .right⟩
  | .mark => ⟨.halted .reject, .mark, .stay⟩

def machine : TM 6 where
  start := 0
  transition := fun q s =>
    match q.val, s with
    | 0, .mark => ⟨.running 1, .one, .right⟩
    | 1, s => carryTransition none s
    | 2, s => carryTransition (some false) s
    | 3, s => carryTransition (some true) s
    | 4, .blank => ⟨.running 5, .blank, .left⟩
    | 5, .zero | 5, .one => ⟨.running 5, s, .left⟩
    | 5, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def cursorTape (grown : Nat) (suffix : BitString) (left : List Symbol) : Tape :=
  fromRight (List.replicate grown .one ++ left) (.mark :: (suffix.map bitToSymbol ++ [.blank]))

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem carry_transition (carry : Option Bool) (s : Symbol) :
    machine.transition (carryState carry) s = carryTransition carry s := by
  cases carry with
  | none => rfl
  | some b => cases b <;> rfl

/-- Carrying allocates one new cell beyond the suffix's old terminator. -/
theorem ripple (carry : Option Bool) (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running (carryState carry),
      fromRight left (suffix.map bitToSymbol ++ [.blank])⟩ (suffix.length + 1) =
      ⟨.running 4, fromRight ((suffix.map bitToSymbol).reverse ++ carrySymbol carry :: left) []⟩ := by
  induction suffix generalizing carry left with
  | nil =>
      simp [steps_succ, steps_zero, step, fromRight, Tape.read,
        carry_transition, carryTransition, Tape.write, applyMove, Tape.moveRight]
  | cons b suffix ih =>
      have hstep := step_right machine (carryState carry) (bitToSymbol b) (carrySymbol carry)
        (.running (carryState (some b))) left (suffix.map bitToSymbol ++ [.blank]) (by
          rw [carry_transition]; cases b <;> rfl)
      have ht := chain (j := 1) hstep (ih (some b) (carrySymbol carry :: left))
      simpa [List.reverse_cons, List.append_assoc, carrySymbol, Nat.add_comm] using ht

/-- The same routine can first install a cursor before a binary suffix. -/
theorem insert_exact (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running 1, fromRight left (suffix.map bitToSymbol ++ [.blank])⟩
      (2 * suffix.length + 3) = ⟨.halted .accept, cursorTape 0 suffix left⟩ := by
  have hturn := step_left machine 4 .blank .blank (.running 5)
    ((suffix.map bitToSymbol).reverse ++ .mark :: left) [] rfl
  have hback := scan_left machine 5 id (suffix.map bitToSymbol).reverse (.mark :: left) [.blank] (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> rfl)
  have hhalt : steps machine ⟨.running 5, cursorTape 0 suffix left⟩ 1 =
      ⟨.halted .accept, cursorTape 0 suffix left⟩ := by rfl
  have hret : steps machine
      ⟨.running 4, fromRight ((suffix.map bitToSymbol).reverse ++ .mark :: left) []⟩
      (1 + suffix.length) = ⟨.running 5, cursorTape 0 suffix left⟩ := by
    apply chain (j := 1) hturn
    simpa [cursorTape, fromLeft, fromRight] using hback
  have ht := chain (chain (ripple none suffix left) hret) hhalt
  have htime : suffix.length + 1 + (1 + suffix.length) + 1 = 2 * suffix.length + 3 := by omega
  rwa [htime] at ht

theorem grow_exact (grown : Nat) (suffix : BitString) (left : List Symbol) :
    steps machine ⟨.running machine.start, cursorTape grown suffix left⟩
      (2 * suffix.length + 4) = ⟨.halted .accept, cursorTape (grown + 1) suffix left⟩ := by
  have hstart := step_right machine 0 .mark .one (.running 1)
    (List.replicate grown .one ++ left) (suffix.map bitToSymbol ++ [.blank]) rfl
  have ht := chain (j := 1) hstart (insert_exact suffix (.one :: (List.replicate grown .one ++ left)))
  have htime : 1 + (2 * suffix.length + 3) = 2 * suffix.length + 4 := by omega
  rw [htime] at ht
  simpa [cursorTape, List.replicate_succ] using ht

def insertMachine : TM 6 := { machine with start := 1 }

theorem insert_run (suffix : BitString) (left : List Symbol) :
    steps insertMachine ⟨.running insertMachine.start, fromRight left (suffix.map bitToSymbol ++ [.blank])⟩
      (2 * suffix.length + 3) = ⟨.halted .accept, cursorTape 0 suffix left⟩ := by
  have heq (c : Config 6) (k : Nat) : steps insertMachine c k = steps machine c k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [steps, ih]; rfl
  rw [heq]
  exact insert_exact suffix left

/-- Fixed repetition expands the existing bound by a constant number of ones. -/
theorem repeat_run (count grown : Nat) (suffix : BitString) (left : List Symbol) :
    ∃ k, k ≤ count * (2 * suffix.length + 4) + 1 ∧
      steps (Repeat.machine machine count) ⟨.running (Repeat.machine machine count).start,
        cursorTape grown suffix left⟩ k = ⟨.halted .accept, cursorTape (grown + count) suffix left⟩ := by
  exact Repeat.bounded_runs machine count (fun i => cursorTape i suffix left) (2 * suffix.length + 4)
    (by intro i; exact ⟨_, Nat.le_refl _, grow_exact i suffix left⟩) grown

end PNP.TM.UnaryGrow
