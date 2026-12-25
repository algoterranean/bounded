import PNP.Complexity.ForwardNP.SimLayout

/-!
# Forward direction — Phase 04: shuttle gadget `walkRightToSep`

The simulated region is a run of homogeneous pairs `[σ,σ]` (`encCell`), ending at
the inhomogeneous separator `sepPair = [zero,one]`. To reach the choice region the
step gadget must scan right *pair-by-pair* (parity-tracked) and stop at the
separator — the single-cell `walkRightToMark` cannot be reused because the
separator is a 2-cell pattern and a spurious `zero,one` can straddle a pair
boundary.

`walkRightToSep` is a 3-state machine:
- state 0 (pair-aligned): read the first cell. `zero → state 1`, else `→ state 2`.
- state 1 (saw a leading `zero`): read the second cell. `one →` HALT (separator!),
  `zero →` it was the data pair `[zero,zero]`, back to state 0.
- state 2 (saw a leading non-`zero`): read the second cell, back to state 0.

It writes every symbol back unchanged, so only the head moves.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

/-- Pair-aligned scan right to the separator `sepPair = [zero,one]`. -/
def walkRightToSep : TM 3 where
  start := ⟨0, by omega⟩
  transition := fun q r =>
    match q.val, r with
    | 0, Symbol.zero =>
        { nextState := MachineState.running ⟨1, by omega⟩, write := Symbol.zero, move := Direction.right }
    | 0, s =>
        { nextState := MachineState.running ⟨2, by omega⟩, write := s, move := Direction.right }
    | 1, Symbol.one =>
        { nextState := MachineState.halted HaltState.accept, write := Symbol.one, move := Direction.stay }
    | 1, s =>
        { nextState := MachineState.running ⟨0, by omega⟩, write := s, move := Direction.right }
    | _, s =>
        { nextState := MachineState.running ⟨0, by omega⟩, write := s, move := Direction.right }

-- ============================================================================
-- Single-step lemmas
-- ============================================================================

/-- State 0 reading `zero`: go to state 1, move right. -/
theorem step_wrs0_zero (t : Tape) (h : t.head = Symbol.zero) :
    step walkRightToSep { state := MachineState.running ⟨0, by omega⟩, tape := t }
      = { state := MachineState.running ⟨1, by omega⟩,
          tape := applyMove (t.write Symbol.zero) Direction.right } := by
  unfold step walkRightToSep
  simp only [Tape.read, h]

/-- State 0 reading `one`: go to state 2, move right. -/
theorem step_wrs0_one (t : Tape) (h : t.head = Symbol.one) :
    step walkRightToSep { state := MachineState.running ⟨0, by omega⟩, tape := t }
      = { state := MachineState.running ⟨2, by omega⟩,
          tape := applyMove (t.write Symbol.one) Direction.right } := by
  unfold step walkRightToSep
  simp only [Tape.read, h]

/-- State 0 reading `blank`: go to state 2, move right. -/
theorem step_wrs0_blank (t : Tape) (h : t.head = Symbol.blank) :
    step walkRightToSep { state := MachineState.running ⟨0, by omega⟩, tape := t }
      = { state := MachineState.running ⟨2, by omega⟩,
          tape := applyMove (t.write Symbol.blank) Direction.right } := by
  unfold step walkRightToSep
  simp only [Tape.read, h]

/-- State 0 reading `mark`: go to state 2, move right. -/
theorem step_wrs0_mark (t : Tape) (h : t.head = Symbol.mark) :
    step walkRightToSep { state := MachineState.running ⟨0, by omega⟩, tape := t }
      = { state := MachineState.running ⟨2, by omega⟩,
          tape := applyMove (t.write Symbol.mark) Direction.right } := by
  unfold step walkRightToSep
  simp only [Tape.read, h]

/-- State 1 reading `zero` (second cell of a `[zero,zero]` data pair): back to
    state 0, move right. -/
theorem step_wrs1_zero (t : Tape) (h : t.head = Symbol.zero) :
    step walkRightToSep { state := MachineState.running ⟨1, by omega⟩, tape := t }
      = { state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove (t.write Symbol.zero) Direction.right } := by
  unfold step walkRightToSep
  simp only [Tape.read, h]

/-- State 1 reading `one` (second cell of the separator): HALT-accept, stay. -/
theorem step_wrs1_one (t : Tape) (h : t.head = Symbol.one) :
    step walkRightToSep { state := MachineState.running ⟨1, by omega⟩, tape := t }
      = { state := MachineState.halted HaltState.accept,
          tape := applyMove (t.write Symbol.one) Direction.stay } := by
  unfold step walkRightToSep
  simp only [Tape.read, h]

/-- State 2 (second cell of a non-`zero` data pair), any symbol: back to state 0,
    move right. -/
theorem step_wrs2 (t : Tape) :
    step walkRightToSep { state := MachineState.running ⟨2, by omega⟩, tape := t }
      = { state := MachineState.running ⟨0, by omega⟩,
          tape := applyMove (t.write t.head) Direction.right } := by
  unfold step walkRightToSep
  simp only [Tape.read]

-- ============================================================================
-- The run lemma (final config after `2·|ps| + 2` steps)
-- ============================================================================

/-- Processing one data pair `[σ,σ]` takes exactly two steps and returns to
    state 0 with the pair pushed onto the left, head at the next cell. -/
private theorem wrs_pair_two_steps (σ : Symbol) (L : List Symbol) (r : Symbol) (rs : List Symbol) :
    steps walkRightToSep
        ⟨MachineState.running ⟨0, by omega⟩, ⟨L, σ, σ :: r :: rs⟩⟩ 2
      = ⟨MachineState.running ⟨0, by omega⟩, ⟨σ :: σ :: L, r, rs⟩⟩ := by
  show step walkRightToSep (step walkRightToSep
      ⟨MachineState.running ⟨0, by omega⟩, ⟨L, σ, σ :: r :: rs⟩⟩) = _
  cases σ with
  | zero =>
      rw [step_wrs0_zero _ rfl]
      have h1 : applyMove ((⟨L, Symbol.zero, Symbol.zero :: r :: rs⟩ : Tape).write Symbol.zero)
                  Direction.right = ⟨Symbol.zero :: L, Symbol.zero, r :: rs⟩ := by
        simp [applyMove, Tape.write, Tape.moveRight]
      rw [h1, step_wrs1_zero _ rfl]
      simp [applyMove, Tape.write, Tape.moveRight]
  | one =>
      rw [step_wrs0_one _ rfl]
      have h1 : applyMove ((⟨L, Symbol.one, Symbol.one :: r :: rs⟩ : Tape).write Symbol.one)
                  Direction.right = ⟨Symbol.one :: L, Symbol.one, r :: rs⟩ := by
        simp [applyMove, Tape.write, Tape.moveRight]
      rw [h1, step_wrs2]
      simp [applyMove, Tape.write, Tape.moveRight]
  | blank =>
      rw [step_wrs0_blank _ rfl]
      have h1 : applyMove ((⟨L, Symbol.blank, Symbol.blank :: r :: rs⟩ : Tape).write Symbol.blank)
                  Direction.right = ⟨Symbol.blank :: L, Symbol.blank, r :: rs⟩ := by
        simp [applyMove, Tape.write, Tape.moveRight]
      rw [h1, step_wrs2]
      simp [applyMove, Tape.write, Tape.moveRight]
  | mark =>
      rw [step_wrs0_mark _ rfl]
      have h1 : applyMove ((⟨L, Symbol.mark, Symbol.mark :: r :: rs⟩ : Tape).write Symbol.mark)
                  Direction.right = ⟨Symbol.mark :: L, Symbol.mark, r :: rs⟩ := by
        simp [applyMove, Tape.write, Tape.moveRight]
      rw [h1, step_wrs2]
      simp [applyMove, Tape.write, Tape.moveRight]

/-- `walkRightToSep` scans the homogeneous-pair run `flatMap encCell ps` and the
    separator, halt-accepting after `2·|ps| + 2` steps with the head on the
    separator's `one`, the tape otherwise unchanged. -/
theorem wrs_config : ∀ (ps : List Symbol) (L tail : List Symbol) (c : Symbol) (cs : List Symbol),
    c :: cs = ps.flatMap encCell ++ sepPair ++ tail →
    steps walkRightToSep ⟨MachineState.running ⟨0, by omega⟩, ⟨L, c, cs⟩⟩ (2 * ps.length + 2)
      = ⟨MachineState.halted HaltState.accept,
         ⟨Symbol.zero :: (ps.flatMap encCell).reverse ++ L, Symbol.one, tail⟩⟩ := by
  intro ps
  induction ps with
  | nil =>
      intro L tail c cs hcells
      simp only [List.flatMap_nil, List.nil_append] at hcells
      rw [show sepPair ++ tail = Symbol.zero :: Symbol.one :: tail from rfl] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      show step walkRightToSep (step walkRightToSep
          ⟨MachineState.running ⟨0, by omega⟩, ⟨L, Symbol.zero, Symbol.one :: tail⟩⟩) = _
      rw [step_wrs0_zero _ rfl]
      have h1 : applyMove ((⟨L, Symbol.zero, Symbol.one :: tail⟩ : Tape).write Symbol.zero)
                  Direction.right = ⟨Symbol.zero :: L, Symbol.one, tail⟩ := by
        simp [applyMove, Tape.write, Tape.moveRight]
      rw [h1, step_wrs1_one _ rfl]
      simp [applyMove, Tape.write]
  | cons σ ps' ih =>
      intro L tail c cs hcells
      have hflat : (σ :: ps').flatMap encCell ++ sepPair ++ tail
          = σ :: σ :: (ps'.flatMap encCell ++ sepPair ++ tail) := by
        simp [List.flatMap_cons, encCell]
      rw [hflat] at hcells
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨r, rs, hR⟩ : ∃ r rs, ps'.flatMap encCell ++ sepPair ++ tail = r :: rs := by
        cases hh : ps'.flatMap encCell with
        | nil => exact ⟨Symbol.zero, Symbol.one :: tail, by simp [sepPair]⟩
        | cons x xs => exact ⟨x, xs ++ sepPair ++ tail, by simp⟩
      have hcount : 2 * (σ :: ps').length + 2 = 2 + (2 * ps'.length + 2) := by
        simp only [List.length_cons]; omega
      rw [hcount, steps_add, hR, wrs_pair_two_steps σ L r rs,
          ih (σ :: σ :: L) tail r rs hR.symm]
      congr 2
      simp [List.flatMap_cons, encCell, List.reverse_cons, List.append_assoc]

/-- `walkRightToSep` is running for every step before it halts at `2·|ps| + 2`. -/
theorem wrs_running : ∀ (ps : List Symbol) (L tail : List Symbol) (c : Symbol) (cs : List Symbol)
    (i : Nat), c :: cs = ps.flatMap encCell ++ sepPair ++ tail → i < 2 * ps.length + 2 →
    ∃ q, (steps walkRightToSep ⟨MachineState.running ⟨0, by omega⟩, ⟨L, c, cs⟩⟩ i).state
          = MachineState.running q := by
  intro ps
  induction ps with
  | nil =>
      intro L tail c cs i hcells hi
      simp only [List.flatMap_nil, List.nil_append] at hcells
      rw [show sepPair ++ tail = Symbol.zero :: Symbol.one :: tail from rfl] at hcells
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcells
      rcases i with _ | _ | k
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · rw [steps_succ, steps_zero, step_wrs0_zero _ rfl]
        exact ⟨⟨1, by omega⟩, rfl⟩
      · simp only [List.length_nil] at hi; omega
  | cons σ ps' ih =>
      intro L tail c cs i hcells hi
      have hflat : (σ :: ps').flatMap encCell ++ sepPair ++ tail
          = σ :: σ :: (ps'.flatMap encCell ++ sepPair ++ tail) := by
        simp [List.flatMap_cons, encCell]
      rw [hflat] at hcells
      obtain ⟨hc, hcs⟩ := List.cons.inj hcells
      subst c; subst cs
      obtain ⟨r, rs, hR⟩ : ∃ r rs, ps'.flatMap encCell ++ sepPair ++ tail = r :: rs := by
        cases hh : ps'.flatMap encCell with
        | nil => exact ⟨Symbol.zero, Symbol.one :: tail, by simp [sepPair]⟩
        | cons x xs => exact ⟨x, xs ++ sepPair ++ tail, by simp⟩
      rcases i with _ | _ | k
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · rw [steps_succ, steps_zero]
        cases σ with
        | zero  => rw [step_wrs0_zero _ rfl];  exact ⟨⟨1, by omega⟩, rfl⟩
        | one   => rw [step_wrs0_one _ rfl];   exact ⟨⟨2, by omega⟩, rfl⟩
        | blank => rw [step_wrs0_blank _ rfl]; exact ⟨⟨2, by omega⟩, rfl⟩
        | mark  => rw [step_wrs0_mark _ rfl];  exact ⟨⟨2, by omega⟩, rfl⟩
      · have hk : k < 2 * ps'.length + 2 := by
          simp only [List.length_cons] at hi; omega
        rw [show k + 2 = 2 + k from by omega, steps_add, hR, wrs_pair_two_steps σ L r rs]
        exact ih (σ :: σ :: L) tail r rs k hR.symm hk

-- ============================================================================
-- Packaged `RunTo` / `RunBounded`
-- ============================================================================

/-- `walkRightToSep` reaches the separator: a `RunTo` from any tape whose cells
    right of the head are a homogeneous-pair run followed by `sepPair` and an
    arbitrary tail. -/
theorem walkRightToSep_run (ps L tail : List Symbol) (c : Symbol) (cs : List Symbol)
    (hcells : c :: cs = ps.flatMap encCell ++ sepPair ++ tail) :
    RunTo walkRightToSep ⟨L, c, cs⟩
      ⟨Symbol.zero :: (ps.flatMap encCell).reverse ++ L, Symbol.one, tail⟩ :=
  ⟨2 * ps.length + 2,
   wrs_config ps L tail c cs hcells,
   fun i hi => wrs_running ps L tail c cs i hcells hi⟩

/-- Step bound for `walkRightToSep`: `2·|ps| + 2`. -/
theorem walkRightToSep_runBounded (ps L tail : List Symbol) (c : Symbol) (cs : List Symbol)
    (hcells : c :: cs = ps.flatMap encCell ++ sepPair ++ tail) :
    RunBounded walkRightToSep ⟨L, c, cs⟩
      ⟨Symbol.zero :: (ps.flatMap encCell).reverse ++ L, Symbol.one, tail⟩
      (2 * ps.length + 2) :=
  runBounded_of_parts walkRightToSep ⟨L, c, cs⟩ (2 * ps.length + 2)
    ⟨Symbol.zero :: (ps.flatMap encCell).reverse ++ L, Symbol.one, tail⟩ (2 * ps.length + 2)
    (congrArg Config.state (wrs_config ps L tail c cs hcells))
    (congrArg Config.tape (wrs_config ps L tail c cs hcells))
    (fun i hi => wrs_running ps L tail c cs i hcells hi)
    (Nat.le_refl _)

end PNP.Complexity
