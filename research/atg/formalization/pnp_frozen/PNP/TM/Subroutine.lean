import PNP.TM.BoundedComposition

/-!
# Bounded calls to an embedded subroutine

The caller supplies a control-state embedding and a separate continuation for
each halt outcome. Transition writes and moves are unchanged. A call returns
on the exact output tape, within the callee's budget, even when that budget
includes padding after halt. In particular, acceptance may resume a controller
while rejection still halts the whole machine.
-/

namespace PNP.TM.Subroutine

def mapState (embed : Fin n → Fin m) (resume : HaltState → MachineState m) :
    MachineState n → MachineState m
  | .running q => .running (embed q)
  | .halted result => resume result

def mapConfig (embed : Fin n → Fin m) (resume : HaltState → MachineState m)
    (c : Config n) : Config m := ⟨mapState embed resume c.state, c.tape⟩

theorem step_running (source : TM n) (target : TM m)
    (embed : Fin n → Fin m) (resume : HaltState → MachineState m)
    (htrans : ∀ q s, target.transition (embed q) s =
      ⟨mapState embed resume (source.transition q s).nextState,
        (source.transition q s).write, (source.transition q s).move⟩)
    (q : Fin n) (tape : Tape) :
    step target (mapConfig embed resume ⟨.running q, tape⟩) =
      mapConfig embed resume (step source ⟨.running q, tape⟩) := by
  simp only [mapConfig, mapState, step, htrans]

theorem steps_before_halt (source : TM n) (target : TM m)
    (embed : Fin n → Fin m) (resume : HaltState → MachineState m)
    (htrans : ∀ q s, target.transition (embed q) s =
      ⟨mapState embed resume (source.transition q s).nextState,
        (source.transition q s).write, (source.transition q s).move⟩)
    (c : Config n) (k : Nat)
    (hrun : ∀ i < k, ∃ q, (steps source c i).state = .running q) :
    steps target (mapConfig embed resume c) k =
      mapConfig embed resume (steps source c k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [steps, ih (by intro i hi; exact hrun i (by omega))]
      obtain ⟨q, hq⟩ := hrun k (by omega)
      have hc : steps source c k = ⟨.running q, (steps source c k).tape⟩ := by
        cases heq : steps source c k
        simp_all
      rw [steps, hc]
      exact step_running source target embed resume htrans q _

/-- Each exit can have its own continuation. No reset of the tape or head is
    hidden in this interface. -/
theorem bounded_run (source : TM n) (target : TM m)
    (embed : Fin n → Fin m) (resume : HaltState → MachineState m)
    (htrans : ∀ q s, target.transition (embed q) s =
      ⟨mapState embed resume (source.transition q s).nextState,
        (source.transition q s).write, (source.transition q s).move⟩)
    (input output : Tape) (budget : Nat) (result : HaltState)
    (h : steps source ⟨.running source.start, input⟩ budget = ⟨.halted result, output⟩) :
    ∃ k, k ≤ budget ∧
      steps target ⟨.running (embed source.start), input⟩ k = ⟨resume result, output⟩ := by
  obtain ⟨j, hj, hr, ht⟩ := first_halt_within source input result h
  refine ⟨j + 1, hj, ?_⟩
  have hm := steps_before_halt source target embed resume htrans
    ⟨.running source.start, input⟩ (j + 1) (by intro i hi; exact hr i (by omega))
  simpa only [ht, mapConfig, mapState] using hm

/-- A running endpoint needs agreement only on transitions that keep the
    source running. This permits the target to replace final dispatch exits. -/
theorem steps_running (source : TM n) (target : TM m) (embed : Fin n → Fin m)
    (htrans : ∀ q s next, (source.transition q s).nextState = .running next →
      target.transition (embed q) s =
        ⟨.running (embed next), (source.transition q s).write, (source.transition q s).move⟩)
    (c : Config n) (k : Nat) (q : Fin n) (hr : (steps source c k).state = .running q) :
    steps target (mapConfig embed MachineState.halted c) k =
      mapConfig embed MachineState.halted (steps source c k) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    cases hc : steps source c k with
    | mk state tape =>
      cases state with
      | halted result =>
        simp only [steps_succ, hc, step] at hr
        cases hr
      | running p =>
        have hs : (steps source c k).state = .running p := by rw [hc]
        have hn : (source.transition p tape.read).nextState = .running q := by
          simpa only [steps_succ, hc, step] using hr
        have ht := htrans p tape.read q hn
        rw [steps_succ, ih p hs, hc]
        simp only [mapConfig, mapState, step, ht]
        rw [steps_succ, hc]
        simp only [step, hn]

/-- A rejecting execution is preserved even if the caller replaces the
source's accepting exits with instruction-dependent continuations. -/
theorem steps_reject (source : TM n) (target : TM m) (embed : Fin n → Fin m)
    (hrunning : ∀ q s next, (source.transition q s).nextState = .running next →
      target.transition (embed q) s =
        ⟨.running (embed next), (source.transition q s).write, (source.transition q s).move⟩)
    (hreject : ∀ q s, (source.transition q s).nextState = .halted .reject →
      target.transition (embed q) s =
        ⟨.halted .reject, (source.transition q s).write, (source.transition q s).move⟩)
    (c : Config n) (k : Nat) (hr : (steps source c k).state = .halted .reject) :
    steps target (mapConfig embed MachineState.halted c) k =
      mapConfig embed MachineState.halted (steps source c k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hc : steps source c k with
    | mk state tape =>
      cases state with
      | halted result =>
        have hs : (steps source c k).state = .halted .reject := by
          simpa only [steps_succ, hc, step] using hr
        rw [steps_succ, ih hs, hc]
        simp only [steps_succ, hc, mapConfig, mapState, step]
      | running q =>
        have hs : (steps source c k).state = .running q := by rw [hc]
        have hn : (source.transition q tape.read).nextState = .halted .reject := by
          simpa only [steps_succ, hc, step] using hr
        rw [steps_succ, steps_running source target embed hrunning c k q hs, hc]
        simp only [mapConfig, mapState, step, hreject q tape.read hn, steps_succ, hc, hn]

end PNP.TM.Subroutine
