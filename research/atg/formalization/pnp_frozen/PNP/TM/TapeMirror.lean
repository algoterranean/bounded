import PNP.TM.Execution

/-! Exact reflection of a tape and its machine dynamics. Reflection changes
only movement directions, so a proved rightward operation supplies a leftward
operation with the same state count, time, and reflected frame guarantees. -/

namespace PNP.TM.TapeMirror

def direction : Direction → Direction
  | .left => .right
  | .right => .left
  | .stay => .stay

def tape (t : Tape) : Tape := ⟨t.right, t.head, t.left⟩
def config (c : Config n) : Config n := ⟨c.state, tape c.tape⟩

def machine (M : TM n) : TM n where
  start := M.start
  transition := fun q s => { M.transition q s with move := direction (M.transition q s).move }

theorem tape_twice (t : Tape) : tape (tape t) = t := by cases t; rfl
theorem config_twice (c : Config n) : config (config c) = c := by cases c; simp [config, tape_twice]

theorem applyMove (t : Tape) (d : Direction) :
    PNP.TM.applyMove (tape t) (direction d) = tape (PNP.TM.applyMove t d) := by
  obtain ⟨left, s, right⟩ := t
  cases d <;> cases left <;> cases right <;> rfl

theorem step (M : TM n) (c : Config n) :
    PNP.TM.step (machine M) (config c) = config (PNP.TM.step M c) := by
  obtain ⟨state, t⟩ := c
  cases state with
  | halted _ => rfl
  | running q =>
    change Config.mk _ (PNP.TM.applyMove (tape (t.write _)) (direction _)) = _
    rw [applyMove]
    rfl

theorem steps (M : TM n) (c : Config n) (k : Nat) :
    PNP.TM.steps (machine M) (config c) k = config (PNP.TM.steps M c k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, ih, step]; rfl

end PNP.TM.TapeMirror
