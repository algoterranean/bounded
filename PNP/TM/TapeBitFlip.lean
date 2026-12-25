import PNP.TM.Execution

/-! Conjugate a machine by exchanging zero and one. Blank and mark remain
fixed. This changes the counter convention without changing arbitrary tape
data after converting back, and preserves the exact number of transitions. -/

namespace PNP.TM.TapeBitFlip

def symbol : Symbol → Symbol
  | .zero => .one
  | .one => .zero
  | .blank => .blank
  | .mark => .mark

theorem symbol_twice (s : Symbol) : symbol (symbol s) = s := by cases s <;> rfl

def tape (t : Tape) : Tape := ⟨t.left.map symbol, symbol t.head, t.right.map symbol⟩
def config (c : Config n) : Config n := ⟨c.state, tape c.tape⟩

def machine (M : TM n) : TM n where
  start := M.start
  transition := fun q s => { M.transition q (symbol s) with write := symbol (M.transition q (symbol s)).write }

theorem list_twice (word : List Symbol) : (word.map symbol).map symbol = word := by
  induction word with
  | nil => rfl
  | cons s word ih => simp only [List.map_cons, symbol_twice, ih]

theorem tape_twice (t : Tape) : tape (tape t) = t := by
  cases t
  simp only [tape, list_twice, symbol_twice]

theorem applyMove (t : Tape) (d : Direction) :
    PNP.TM.applyMove (tape t) d = tape (PNP.TM.applyMove t d) := by
  obtain ⟨left, s, right⟩ := t
  cases d <;> cases left <;> cases right <;> rfl

theorem step (M : TM n) (c : Config n) :
    PNP.TM.step (machine M) (config c) = config (PNP.TM.step M c) := by
  obtain ⟨state, t⟩ := c
  cases state with
  | halted _ => rfl
  | running q =>
    simp only [PNP.TM.step, machine, config, tape, Tape.read, symbol_twice]
    exact congrArg (Config.mk _) (applyMove (t.write (M.transition q t.head).write) _)

theorem steps (M : TM n) (c : Config n) (k : Nat) :
    PNP.TM.steps (machine M) (config c) k = config (PNP.TM.steps M c k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, ih, step]; rfl

end PNP.TM.TapeBitFlip
