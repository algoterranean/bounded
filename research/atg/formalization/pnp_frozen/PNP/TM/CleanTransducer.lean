import PNP.TM.BoundedComposition
import PNP.TM.TapeEquivStep

/-! Transducers whose accepting output is equivalent to a fresh input tape.
This stronger contract supports sequential composition with arbitrary machines,
including machines that move left or inspect cells beyond the output word. -/
namespace PNP.TM
open PNP.Strings PNP.Complexity Tape

theorem ListEquiv.append_blank (symbols : List Symbol) :
    ListEquiv (symbols ++ [.blank]) symbols := by
  induction symbols with
  | nil => exact ListEquiv.blank_nil
  | cons s rest ih => intro n; cases n with
    | zero => rfl
    | succ n => exact ih n

theorem readBits_of_listEquiv {symbols : List Symbol} {word : BitString}
    (h : ListEquiv symbols (word.map bitToSymbol)) : readBits symbols = some word := by
  induction word generalizing symbols with
  | nil =>
      cases symbols with
      | nil => rfl
      | cons s rest => have hs := h 0; change s = .blank at hs; subst s; rfl
  | cons b word ih =>
      cases symbols with
      | nil => have hs := h 0; cases b <;> cases hs
      | cons s rest =>
          have hs := h 0
          change s = bitToSymbol b at hs
          subst s
          have ht : ListEquiv rest (word.map bitToSymbol) := fun n => h (n + 1)
          cases b <;> simp [bitToSymbol, readBits, ih ht]

theorem readOutput_of_tapeEquiv {t : Tape} {word : BitString}
    (h : TapeEquiv t (initTape word)) : readOutput t = some word := by
  cases word with
  | nil => have hs := h.1; change t.head = .blank at hs; simp [readOutput, hs, readBits]
  | cons b word =>
      apply readBits_of_listEquiv
      intro n
      cases n with
      | zero => exact h.1
      | succ n => exact h.2.2 n

/-- Transfer a complete run to an equivalent starting tape, preserving time
and halt outcome. The finite list representation of the final tape may differ. -/
theorem run_of_tapeEquiv (M : TM n) {input canonical output : Tape}
    {k : Nat} {result : HaltState} (he : TapeEquiv input canonical)
    (hr : steps M ⟨.running M.start, canonical⟩ k = ⟨.halted result, output⟩) :
    ∃ actual, steps M ⟨.running M.start, input⟩ k = ⟨.halted result, actual⟩ ∧
      TapeEquiv actual output := by
  have ht := steps_TapeEquiv M (.running M.start) he k
  rw [hr] at ht
  refine ⟨_, ?_, ht.2⟩
  have hs : (steps M ⟨.running M.start, input⟩ k).state = .halted result := ht.1
  rw [← hs]

def CleanOutputsWithin (M : TM n) (input output : BitString) (budget : Nat) : Prop :=
  ∃ k, k ≤ budget ∧ ∃ tape,
    steps M (initConfig M input) k = ⟨.halted .accept, tape⟩ ∧ TapeEquiv tape (initTape output)

def CleanComputesWithin (M : TM n) (f : BitString → BitString) (time : Nat → Nat) : Prop :=
  ∀ input, CleanOutputsWithin M input (f input) (time input.length)

def CleanPolyTimeFunction (f : BitString → BitString) : Prop :=
  ∃ n, ∃ M : TM n, ∃ p : Polynomial, CleanComputesWithin M f (Polynomial.eval p)

theorem CleanOutputsWithin.outputsWithin {M : TM n} {input output : BitString} {budget : Nat}
    (h : CleanOutputsWithin M input output budget) : OutputsWithin M input output budget := by
  obtain ⟨k, hk, tape, hr, he⟩ := h
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hr]; exact ⟨.accept, rfl⟩
  · rw [hr]; exact readOutput_of_tapeEquiv he

theorem CleanPolyTimeFunction.polyTimeFunction {f : BitString → BitString}
    (h : CleanPolyTimeFunction f) : PolyTimeFunction f := by
  obtain ⟨n, M, p, hp⟩ := h
  exact ⟨n, M, p, fun input => (hp input).outputsWithin⟩

theorem CleanOutputsWithin.seq {M : TM n} {D : TM m} {input middle output : BitString}
    {a b : Nat} (hf : CleanOutputsWithin M input middle a)
    (hg : CleanOutputsWithin D middle output b) :
    CleanOutputsWithin (TM.seq M D) input output (a + b) := by
  obtain ⟨j, hj, t, ht, he⟩ := hf
  obtain ⟨k, hk, u, hu, he'⟩ := hg
  obtain ⟨v, hv, hv'⟩ := run_of_tapeEquiv D he hu
  obtain ⟨s, hs, hr⟩ := seq_bounded_runs M D _ _ _ j k .accept ht hv
  exact ⟨s, by omega, v, hr, hv'.trans he'⟩

theorem CleanPolyTimeFunction.comp {f g : BitString → BitString}
    (hf : CleanPolyTimeFunction f) (hg : CleanPolyTimeFunction g) :
    CleanPolyTimeFunction (g ∘ f) := by
  obtain ⟨r, hr⟩ := polyTimeFunction_output_length hf.polyTimeFunction
  obtain ⟨n, M, p, hp⟩ := hf
  obtain ⟨m, D, q, hq⟩ := hg
  refine ⟨n + m, TM.seq M D, Polynomial.add p (Polynomial.compose q r), ?_⟩
  intro input
  obtain ⟨k, hk, t, ht, he⟩ := (hp input).seq (hq (f input))
  refine ⟨k, ?_, t, ht, he⟩
  rw [Polynomial.eval_add, Polynomial.eval_compose]
  exact Nat.le_trans hk (Nat.add_le_add_left (Polynomial.eval_mono q (hr input)) _)

end PNP.TM
