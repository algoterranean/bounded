import PNP.TM.Combinators
import PNP.TM.Transducer

/-!
# Bounded composition on the actual intermediate tape

The existing `seq` combinator redirects the first machine's accepting
transition into the second machine's start state, with no extra transition.
This interface accepts bounded halting witnesses, which may include padding
after the first halt. It extracts the first accepting time and reuses the
existing control-state simulation lemmas. Either final halt outcome is allowed.

The second run must start on the exact tape produced by the first. This is not
a closure theorem for arbitrary transducer output specifications: tape cleanup
and entry-layout compatibility still have to be proved for each application.
-/

namespace PNP.TM

/-- A halting run from a running start has a first halting transition,
    with no earlier halted state, within every claimed halting budget. -/
theorem first_halt_within (M : TM n) (tape : Tape) (outcome : HaltState)
    {budget : Nat} {output : Tape}
    (h : steps M ⟨.running M.start, tape⟩ budget = ⟨.halted outcome, output⟩) :
    ∃ j, j + 1 ≤ budget ∧
      (∀ i ≤ j, ∃ q, (steps M ⟨.running M.start, tape⟩ i).state = .running q) ∧
      steps M ⟨.running M.start, tape⟩ (j + 1) = ⟨.halted outcome, output⟩ := by
  induction budget with
  | zero => cases congrArg Config.state h
  | succ budget ih =>
      cases hs : (steps M ⟨.running M.start, tape⟩ budget).state with
      | halted result =>
          have hstay := halted_stays (tm := M) ⟨result, hs⟩
          have hearlier : steps M ⟨.running M.start, tape⟩ budget = ⟨.halted outcome, output⟩ := by
            rw [← hstay]
            exact h
          obtain ⟨j, hj, hr, ht⟩ := ih hearlier
          exact ⟨j, Nat.le_succ_of_le hj, hr, ht⟩
      | running q =>
          refine ⟨budget, Nat.le_refl _, ?_, h⟩
          intro i hi
          cases hs' : (steps M ⟨.running M.start, tape⟩ i).state with
          | running q' => exact ⟨q', rfl⟩
          | halted result =>
              have hstay := steps_of_halted (M := M) ⟨result, hs'⟩ (budget - i)
              have heq : steps M ⟨.running M.start, tape⟩ budget =
                  steps M ⟨.running M.start, tape⟩ i := by
                rw [← Nat.add_sub_of_le hi, steps_add]
                exact hstay
              have hstate := congrArg Config.state heq
              rw [hs, hs'] at hstate
              cases hstate

/-- An accepting run has a first accepting transition within its budget. -/
theorem first_accept_within (M : TM n) (tape : Tape) {budget : Nat} {output : Tape}
    (h : steps M ⟨.running M.start, tape⟩ budget = ⟨.halted .accept, output⟩) :
    ∃ j, j + 1 ≤ budget ∧
      (∀ i ≤ j, ∃ q, (steps M ⟨.running M.start, tape⟩ i).state = .running q) ∧
      steps M ⟨.running M.start, tape⟩ (j + 1) = ⟨.halted .accept, output⟩ :=
  first_halt_within M tape .accept h

/-- Rejection by the first component stops the composition within the same
    budget, on exactly its rejecting tape. The second component is not run. -/
theorem seq_bounded_reject (M₁ : TM n) (M₂ : TM m) (input output : Tape)
    (budget : Nat)
    (h : steps M₁ ⟨.running M₁.start, input⟩ budget = ⟨.halted .reject, output⟩) :
    ∃ k, k ≤ budget ∧
      steps (seq M₁ M₂) ⟨.running (seq M₁ M₂).start, input⟩ k =
        ⟨.halted .reject, output⟩ := by
  obtain ⟨j, hj, hr, ht⟩ := first_halt_within M₁ input .reject h
  refine ⟨j + 1, hj, ?_⟩
  obtain ⟨q, hq⟩ := hr j (Nat.le_refl _)
  have hc : steps M₁ ⟨.running M₁.start, input⟩ j =
      ⟨.running q, (steps M₁ ⟨.running M₁.start, input⟩ j).tape⟩ := by
    cases heq : steps M₁ ⟨.running M₁.start, input⟩ j
    simp_all
  rw [steps] at ht ⊢
  change step (seq M₁ M₂)
    (steps (seq M₁ M₂) ⟨liftStateLeft m (.running M₁.start), input⟩ j) = _
  rw [steps_seq_left_match M₁ M₂ ⟨.running M₁.start, input⟩ j hr, hq]
  rw [hc] at ht
  have hs := congrArg Config.state ht
  have houtput := congrArg Config.tape ht
  simp only [step] at hs houtput
  simp only [liftStateLeft]
  rw [step_seq_left]
  simp only [liftTransitionLeftRedirect, hs, liftStateLeft, houtput]

/-- Compose through a running dispatch state as well as a halting exit.
    The second component's finite-control result is retained in the composition. -/
theorem seq_bounded_prefix (M₁ : TM n) (M₂ : TM m) (input middle output : Tape)
    (firstBudget secondBudget : Nat) (state : MachineState m)
    (hfirst : steps M₁ ⟨.running M₁.start, input⟩ firstBudget = ⟨.halted .accept, middle⟩)
    (hsecond : steps M₂ ⟨.running M₂.start, middle⟩ secondBudget = ⟨state, output⟩) :
    ∃ k, k ≤ firstBudget + secondBudget ∧
      steps (seq M₁ M₂) ⟨.running (seq M₁ M₂).start, input⟩ k = ⟨liftStateRight n state, output⟩ := by
  obtain ⟨j, hj, hr, ht⟩ := first_accept_within M₁ input hfirst
  refine ⟨j + 1 + secondBudget, Nat.add_le_add_right hj _, ?_⟩
  have hredirect := steps_seq_redirect_config M₁ M₂ ⟨.running M₁.start, input⟩ middle j hr
    (congrArg Config.state ht) (congrArg Config.tape ht)
  rw [steps_add]
  change steps (seq M₁ M₂)
    (steps (seq M₁ M₂) ⟨liftStateLeft m (.running M₁.start), input⟩ (j + 1)) secondBudget = _
  rw [hredirect]
  change steps (seq M₁ M₂) ⟨liftStateRight n (.running M₂.start), middle⟩ secondBudget = _
  rw [steps_seq_right_match M₁ M₂ ⟨.running M₂.start, middle⟩ secondBudget, hsecond]

/-- Chain prepared-tape runs within the sum of their budgets. The first run
    accepts to continue; the second may accept or reject. -/
theorem seq_bounded_runs (M₁ : TM n) (M₂ : TM m) (input middle output : Tape)
    (firstBudget secondBudget : Nat) (result : HaltState)
    (hfirst : steps M₁ ⟨.running M₁.start, input⟩ firstBudget = ⟨.halted .accept, middle⟩)
    (hsecond : steps M₂ ⟨.running M₂.start, middle⟩ secondBudget = ⟨.halted result, output⟩) :
    ∃ k, k ≤ firstBudget + secondBudget ∧
      steps (seq M₁ M₂) ⟨.running (seq M₁ M₂).start, input⟩ k = ⟨.halted result, output⟩ :=
  seq_bounded_prefix M₁ M₂ input middle output firstBudget secondBudget (.halted result) hfirst hsecond

end PNP.TM
