import PNP.TM.Decidability
import PNP.Complexity.Polynomial

/-!
# Actual machine computation of string functions

The output is the binary word beginning under the halted head, terminated by a
blank (or the implicit blanks past the finite tape representation). Encountering
a marker before the terminator makes the output invalid. This convention allows
workspace to the left of the head. Composition will require a separate cleanup
or simulation theorem; a preimage-closure property is not used as a definition
of polynomial-time computation.
-/

namespace PNP.TM

open PNP.Strings PNP.Complexity

/-- Read a blank-terminated binary output; markers are not output bits. -/
def readBits : List Symbol → Option BitString
  | [] => some []
  | .blank :: _ => some []
  | .mark :: _ => none
  | .zero :: rest => (readBits rest).map (false :: ·)
  | .one :: rest => (readBits rest).map (true :: ·)

def readOutput (t : Tape) : Option BitString := readBits (t.head :: t.right)

theorem readBits_map (input : BitString) :
    readBits (input.map bitToSymbol) = some input := by
  induction input with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [bitToSymbol, readBits, ih]

/-- A terminating blank protects arbitrary following workspace from the
    output reader, including markers and nonbinary contents. -/
theorem readBits_map_blank (input : BitString) (rest : List Symbol) :
    readBits (input.map bitToSymbol ++ .blank :: rest) = some input := by
  induction input with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [bitToSymbol, readBits, ih]

@[simp] theorem readOutput_initTape (input : BitString) :
    readOutput (initTape input) = some input := by
  cases input with
  | nil => rfl
  | cons b bs =>
      cases b <;> simp [readOutput, initTape, bitToSymbol, readBits, readBits_map]

/-- A successful transducer run: the machine really halts and its tape really
    contains the specified output within the stated number of machine steps. -/
def OutputsWithin (M : TM n) (input output : BitString) (budget : Nat) : Prop :=
  ∃ k, k ≤ budget ∧ (steps M (initConfig M input) k).IsHalted ∧
    readOutput (steps M (initConfig M input) k).tape = some output

def ComputesWithin (M : TM n) (f : BitString → BitString) (time : Nat → Nat) : Prop :=
  ∀ input, OutputsWithin M input (f input) (time input.length)

/-- A machine witness, an actual output condition, and a polynomial step bound. -/
def PolyTimeFunction (f : BitString → BitString) : Prop :=
  ∃ n, ∃ M : TM n, ∃ p : Polynomial, ComputesWithin M f (Polynomial.eval p)

theorem steps_of_halted {M : TM n} {c : Config n} (h : c.IsHalted) (k : Nat) :
    steps M c k = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, ih, halted_stays h]

theorem steps_eq_of_halted {M : TM n} {c : Config n} {j k : Nat}
    (hj : (steps M c j).IsHalted) (hk : (steps M c k).IsHalted) :
    steps M c j = steps M c k := by
  calc
    steps M c j = steps M c (j + k) := by rw [steps_add, steps_of_halted hj]
    _ = steps M c (k + j) := by rw [Nat.add_comm j k]
    _ = steps M c k := by rw [steps_add, steps_of_halted hk]

/-- A deterministic transducer cannot produce different outputs at different
    claimed halt times. This also excludes using a transient tape as output. -/
theorem OutputsWithin.functional {M : TM n} {input a b : BitString} {s t : Nat}
    (ha : OutputsWithin M input a s) (hb : OutputsWithin M input b t) : a = b := by
  obtain ⟨j, _, hj, hja⟩ := ha
  obtain ⟨k, _, hk, hkb⟩ := hb
  have hsame : steps M (initConfig M input) j = steps M (initConfig M input) k := by
    calc
      steps M (initConfig M input) j = steps M (initConfig M input) (j + k) := by
        rw [steps_add, steps_of_halted hj]
      _ = steps M (initConfig M input) (k + j) := by rw [Nat.add_comm j k]
      _ = steps M (initConfig M input) k := by rw [steps_add, steps_of_halted hk]
  rw [hsame, hkb] at hja
  exact Option.some.inj hja.symm

theorem OutputsWithin.mono {M : TM n} {input output : BitString} {s t : Nat}
    (h : OutputsWithin M input output s) (hst : s ≤ t) :
    OutputsWithin M input output t := by
  obtain ⟨k, hk, hh, ho⟩ := h
  exact ⟨k, Nat.le_trans hk hst, hh, ho⟩

theorem ComputesWithin.halts {M : TM n} {f : BitString → BitString} {time}
    (h : ComputesWithin M f time) (input : BitString) : halts M input := by
  obtain ⟨k, _, hh, _⟩ := h input
  exact ⟨k, hh⟩

theorem readBits_length {symbols : List Symbol} {output : BitString}
    (h : readBits symbols = some output) : output.length ≤ symbols.length := by
  induction symbols generalizing output with
  | nil => simp [readBits] at h; subst output; exact Nat.le_refl _
  | cons s rest ih =>
      cases s with
      | blank => simp [readBits] at h; subst output; simp
      | mark => simp [readBits] at h
      | zero =>
          cases hr : readBits rest with
          | none => simp [readBits, hr] at h
          | some bs =>
              simp [readBits, hr] at h
              subst output
              have hb := ih hr
              simp only [List.length_cons]; omega
      | one =>
          cases hr : readBits rest with
          | none => simp [readBits, hr] at h
          | some bs =>
              simp [readBits, hr] at h
              subst output
              have hb := ih hr
              simp only [List.length_cons]; omega

/-- Number of explicitly represented tape cells. -/
def tapeSpan (t : Tape) : Nat := t.left.length + 1 + t.right.length

private theorem move_span (t : Tape) (direction : Direction) :
    tapeSpan (applyMove t direction) ≤ tapeSpan t + 1 := by
  cases t with
  | mk left head right =>
      cases direction with
      | stay => simp [applyMove]
      | left => cases left <;> simp [applyMove, Tape.moveLeft, tapeSpan] <;> omega
      | right => cases right <;> simp [applyMove, Tape.moveRight, tapeSpan] <;> omega

private theorem step_span (M : TM n) (c : Config n) :
    tapeSpan (step M c).tape ≤ tapeSpan c.tape + 1 := by
  unfold step
  cases c.state with
  | halted _ => change tapeSpan c.tape ≤ tapeSpan c.tape + 1; omega
  | running q => exact move_span (c.tape.write (M.transition q c.tape.read).write) _

theorem steps_span (M : TM n) (c : Config n) (k : Nat) :
    tapeSpan (steps M c k).tape ≤ tapeSpan c.tape + k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
      have h := step_span M (steps M c k)
      simp only [steps_succ]
      omega

/-- The output cannot contain more bits than the input plus the number of
    visited new cells. The extra one covers the initially blank empty tape. -/
theorem OutputsWithin.output_length {M : TM n} {input output : BitString} {budget : Nat}
    (h : OutputsWithin M input output budget) :
    output.length ≤ input.length + budget + 1 := by
  obtain ⟨k, hk, _, ho⟩ := h
  have hout := readBits_length ho
  have hspan := steps_span M (initConfig M input) k
  have hinit : tapeSpan (initConfig M input).tape ≤ input.length + 1 := by
    cases input <;> simp [initConfig, initTape, tapeSpan] <;> omega
  simp only [List.length_cons] at hout
  unfold tapeSpan at hspan hinit
  omega

theorem polyTimeFunction_output_length {f : BitString → BitString}
    (h : PolyTimeFunction f) :
    ∃ p : Polynomial, ∀ input, (f input).length ≤ Polynomial.eval p input.length := by
  obtain ⟨n, M, p, hp⟩ := h
  refine ⟨Polynomial.add p [1, 1], ?_⟩
  intro input
  have hlen := (hp input).output_length
  simp only [Polynomial.eval_add, Polynomial.eval, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one]
  omega

/-- A one-state identity transducer, preserving its input in one step. -/
def identityTransducer : TM 1 where
  start := ⟨0, by decide⟩
  transition := fun _ s => ⟨.halted .accept, s, .stay⟩

theorem identityTransducer_computes :
    ComputesWithin identityTransducer id (fun _ => 1) := by
  intro input
  refine ⟨1, Nat.le_refl _, ⟨.accept, rfl⟩, ?_⟩
  change readOutput (initTape input) = some input
  exact readOutput_initTape input

theorem polyTimeFunction_id : PolyTimeFunction id :=
  ⟨1, identityTransducer, [1], identityTransducer_computes⟩

end PNP.TM
