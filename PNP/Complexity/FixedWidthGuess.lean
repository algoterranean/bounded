import PNP.Complexity.NTMCombinators
import PNP.TM.BinaryCounter

/-! An actual finite NTM guesses exactly the bits in a delimited zero field.
Every accepting run preserves the width and exterior tape, and every bit
string of that width has a linear-length run. A deterministic rewind restores
the original left-anchor convention for subsequent checkers. -/
namespace PNP.Complexity.FixedWidthGuess

open PNP.TM PNP.TM.SegmentScan PNP.Strings

def machine : NTM 2 where
  start := 0
  transition := fun q s tr => match q.val, s with
    | 0, .mark => tr = ⟨.running 1, .mark, .right⟩
    | 1, .zero => ∃ b : Bool, tr = ⟨.running 1, bitToSymbol b, .right⟩
    | 1, .mark => tr = ⟨.halted .accept, .mark, .stay⟩
    | _, _ => False

def initial (width : Nat) (tail : List Symbol) : Tape :=
  BinaryCounter.layout (List.replicate width false) [] tail

def cursor (guessed : BitString) (remaining : Nat) (tail : List Symbol) : Tape :=
  fromRight ((guessed.map bitToSymbol).reverse ++ [.mark])
    (List.replicate remaining .zero ++ .mark :: tail)

theorem start_step (width : Nat) (tail : List Symbol) (c : Config 2) :
    NTM.stepRel machine ⟨.running 0, initial width tail⟩ c ↔
      c = ⟨.running 1, cursor [] width tail⟩ := by
  cases width <;> simp [NTM.stepRel, machine, initial, BinaryCounter.layout, cursor, fromRight,
    Tape.read, Tape.write, applyMove, Tape.moveRight, List.replicate_succ, bitToSymbol]

theorem bit_step (guessed : BitString) (remaining : Nat) (tail : List Symbol) (c : Config 2) :
    NTM.stepRel machine ⟨.running 1, cursor guessed (remaining + 1) tail⟩ c ↔
      ∃ b : Bool, c = ⟨.running 1, cursor (guessed ++ [b]) remaining tail⟩ := by
  cases remaining <;> simp [NTM.stepRel, machine, cursor, fromRight, Tape.read, Tape.write,
    applyMove, Tape.moveRight, List.replicate_succ, List.map_append, List.reverse_append]

theorem finish_step (guessed : BitString) (tail : List Symbol) (c : Config 2) :
    NTM.stepRel machine ⟨.running 1, cursor guessed 0 tail⟩ c ↔
      c = ⟨.halted .accept, cursor guessed 0 tail⟩ := by
  simp [NTM.stepRel, machine, cursor, fromRight, Tape.read, Tape.write, applyMove]

def Invariant (width : Nat) (tail : List Symbol) (c : Config 2) : Prop :=
  c = ⟨.running 0, initial width tail⟩ ∨
    (∃ guessed remaining, guessed.length + remaining = width ∧
      c = ⟨.running 1, cursor guessed remaining tail⟩) ∨
    (∃ guessed, guessed.length = width ∧ c = ⟨.halted .accept, cursor guessed 0 tail⟩)

theorem invariant_step {width : Nat} {tail : List Symbol} {c d : Config 2}
    (h : Invariant width tail c) (hs : NTM.stepRel machine c d) : Invariant width tail d := by
  rcases h with rfl | ⟨guessed, remaining, hlen, rfl⟩ | ⟨guessed, hlen, rfl⟩
  · exact Or.inr (Or.inl ⟨[], width, by simp, (start_step width tail d).mp hs⟩)
  · cases remaining with
    | zero => exact Or.inr (Or.inr ⟨guessed, by omega, (finish_step guessed tail d).mp hs⟩)
    | succ remaining =>
        obtain ⟨b, hd⟩ := (bit_step guessed remaining tail d).mp hs
        have hn : (guessed ++ [b]).length + remaining = width := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        exact Or.inr (Or.inl ⟨guessed ++ [b], remaining, hn, hd⟩)
  · have hd : d = ⟨.halted .accept, cursor guessed 0 tail⟩ := hs
    exact Or.inr (Or.inr ⟨guessed, hlen, hd⟩)

theorem invariant (width : Nat) (tail : List Symbol) (time : Nat) (c : Config 2)
    (h : NTM.reachIn machine ⟨.running machine.start, initial width tail⟩ c time) :
    Invariant width tail c := by
  induction time generalizing c with
  | zero => exact Or.inl h
  | succ time ih => obtain ⟨d, hd, hs⟩ := h; exact invariant_step (ih d hd) hs

theorem accepted (width : Nat) (tail : List Symbol) (time : Nat) (out : Tape)
    (h : NTM.reachIn machine ⟨.running machine.start, initial width tail⟩ ⟨.halted .accept, out⟩ time) :
    ∃ guessed, guessed.length = width ∧ out = cursor guessed 0 tail := by
  rcases invariant width tail time _ h with he | ⟨_, _, _, he⟩ | ⟨g, hg, he⟩
  · cases he
  · cases he
  · exact ⟨g, hg, congrArg Config.tape he⟩

theorem write_run (written bits : BitString) (remaining : Nat) (tail : List Symbol) :
    NTM.reachIn machine ⟨.running 1, cursor written (bits.length + remaining) tail⟩
      ⟨.running 1, cursor (written ++ bits) remaining tail⟩ bits.length := by
  induction bits generalizing written with
  | nil => simp only [List.length_nil, Nat.zero_add, List.append_nil, NTM.reachIn]
  | cons b bits ih =>
      have hstep := (bit_step written (bits.length + remaining) tail _).mpr ⟨b, rfl⟩
      have hone := (reachIn_one machine _ _).mpr hstep
      have hr := reachIn_trans machine hone (ih (written ++ [b]))
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 bits.length, Nat.add_comm 1 remaining,
        List.append_assoc, List.singleton_append] using hr

theorem run (guessed : BitString) (tail : List Symbol) :
    NTM.reachIn machine ⟨.running machine.start, initial guessed.length tail⟩
      ⟨.halted .accept, cursor guessed 0 tail⟩ (guessed.length + 2) := by
  have hs := (reachIn_one machine _ _).mpr ((start_step guessed.length tail _).mpr rfl)
  have hw := write_run [] guessed 0 tail
  simp only [Nat.add_zero, List.nil_append] at hw
  have hf := (reachIn_one machine _ _).mpr ((finish_step guessed tail _).mpr rfl)
  have hr := reachIn_trans machine (reachIn_trans machine hs hw) hf
  simpa only [Nat.add_comm 1 guessed.length, Nat.add_assoc] using hr

def rewind : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem rewind_run (guessed : BitString) (tail : List Symbol) :
    steps rewind ⟨.running rewind.start, cursor guessed 0 tail⟩ (guessed.length + 2) =
      ⟨.halted .accept, BinaryCounter.layout guessed [] tail⟩ := by
  have hs := step_left rewind 0 .mark .mark (.running 1)
    ((guessed.map bitToSymbol).reverse ++ [.mark]) tail rfl
  have hw := scan_left rewind 1 id (guessed.map bitToSymbol).reverse [.mark] (.mark :: tail) (by
    intro s hs
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
    cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at hw
  have hf : steps rewind ⟨.running 1, fromLeft [.mark] (guessed.map bitToSymbol ++ .mark :: tail)⟩ 1 =
      ⟨.halted .accept, BinaryCounter.layout guessed [] tail⟩ := rfl
  change steps rewind ⟨.running rewind.start, cursor guessed 0 tail⟩ 1 = _ at hs
  have hr : steps rewind ⟨.running rewind.start, cursor guessed 0 tail⟩ ((1 + guessed.length) + 1) =
      ⟨.halted .accept, BinaryCounter.layout guessed [] tail⟩ := by rw [steps_add, steps_add, hs, hw, hf]
  simpa only [Nat.add_comm 1 guessed.length, Nat.add_assoc] using hr

end PNP.Complexity.FixedWidthGuess
