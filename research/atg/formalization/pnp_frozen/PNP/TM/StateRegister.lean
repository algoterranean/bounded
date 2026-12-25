import PNP.TM.RetainedStart
import PNP.TM.TapeEquivStep
import PNP.TM.Encoding

/-!
# Replace a stored state from a unary value on tape

The register occupies the tape's left exterior, bounded by two marks. The
head starts immediately right of its right mark, on a terminated unary source
field. This fifteen-state routine erases the old register, copies the source
value leftward, and returns to the unchanged source. It handles arbitrary
jumps, including zero, growth, shrinkage, and both encoded halting states.

The output contract uses `TapeEquiv`: shrinking can leave explicit trailing
blanks in the zipper. All represented cells, including the arbitrary suffix,
agree exactly. The contract also accepts equivalent input tapes, so those
trailing blanks do not prevent reuse. The source must already be positioned
and validated; this is not a transition decoder or a route from the replay
anchor. Routine acceptance means the load completed, even for a stored reject
state. An invalid source is not an atomic, old-value-preserving failure.
-/

namespace PNP.TM.StateRegister

open PNP.Strings SegmentScan Tape Encoding

def layout (state source : Nat) (later : List Symbol) : Tape :=
  fromRight (.mark :: RetainedStart.stateFrame state) (List.replicate source .one ++ .zero :: later)

def erasedTape (old source : Nat) (later : List Symbol) : Tape :=
  fromRight (.mark :: List.replicate (old + 1) .blank) (List.replicate source .one ++ .zero :: later)

def clearMachine : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, _ => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .one => ⟨.running 2, .blank, .left⟩
    | 2, .mark => ⟨.running 3, .blank, .right⟩
    | 3, .blank => ⟨.running 3, .blank, .right⟩
    | 3, .mark => ⟨.halted .accept, .mark, .right⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

/-- Enter the copying phase directly, with no raw-input header prelude. -/
def loadMachine : TM 11 := { RetainedStart.machine with start := 3 }
def machine : TM 15 := seq clearMachine loadMachine

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem clear_exact (old source : Nat) (later : List Symbol) :
    steps clearMachine ⟨.running clearMachine.start, layout old source later⟩ (2 * old + 4) =
      ⟨.halted .accept, erasedTape old source later⟩ := by
  let tail := List.replicate source Symbol.one ++ .zero :: later
  have he : steps clearMachine ⟨.running clearMachine.start, layout old source later⟩ 2 =
      ⟨.running 2, fromLeft (List.replicate old .one ++ [.mark]) (.mark :: tail)⟩ := by
    cases source <;> cases old <;> rfl
  have hs := scan_left clearMachine 2 (fun _ => .blank) (List.replicate old .one) [.mark] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate, List.reverse_replicate, List.length_replicate] at hs
  have hm := step_right clearMachine 2 .mark .blank (.running 3) [] (List.replicate old .blank ++ .mark :: tail) rfl
  have hb := scan_right clearMachine 3 id (List.replicate old .blank) [.blank] (.mark :: tail) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at hb
  have hh := step_right clearMachine 3 .mark .mark (.halted .accept) (List.replicate old .blank ++ [.blank]) tail rfl
  have ht := chain (chain (chain (chain he hs) (k := 1) hm) hb) (k := 1) hh
  have htime : 2 + old + 1 + old + 1 = 2 * old + 4 := by omega
  rw [htime] at ht
  simpa only [erasedTape, List.replicate_succ', tail] using ht

private theorem getAt_blanks (count index : Nat) : Tape.getAt (List.replicate count .blank) index = .blank := by
  induction count generalizing index with
  | zero => rfl
  | succ count ih => cases index with
    | zero => rfl
    | succ index => exact ih index

theorem erased_equiv (old source : Nat) (later : List Symbol) :
    TapeEquiv (erasedTape old source later)
      (RetainedStart.copyTape [] 0 (List.replicate source .one ++ .zero :: later)) := by
  have hl : ListEquiv (.mark :: List.replicate (old + 1) .blank) [.mark] := by
    intro index
    cases index with
    | zero => rfl
    | succ index => exact getAt_blanks (old + 1) index
  cases source <;> exact ⟨rfl, hl, ListEquiv.refl _⟩

private theorem load_steps (c : Config 11) (k : Nat) : steps loadMachine c k = steps RetainedStart.machine c k := by
  have hs (c : Config 11) : step loadMachine c = step RetainedStart.machine c := by
    cases c.state <;> rfl
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ, steps_succ, ih, hs]

theorem load_exact (source : Nat) (later : List Symbol) :
    steps loadMachine ⟨.running loadMachine.start,
      RetainedStart.copyTape [] 0 (List.replicate source .one ++ .zero :: later)⟩
      (source * (2 * source + 6) + 4) = ⟨.halted .accept, layout source source later⟩ := by
  have hc := RetainedStart.copy_ones [] 0 source (.zero :: later)
  simp only [List.nil_append, Nat.zero_add, List.length_nil, Nat.mul_zero] at hc
  have hf := RetainedStart.finish (List.replicate source true) source later
  have ht := chain hc hf
  have htime : source * (2 * source + 3) + ((List.replicate source true).length + 2 * source + 4) =
      source * (2 * source + 6) + 4 := by simp only [List.length_replicate, Nat.mul_add]; omega
  rw [htime] at ht
  rw [load_steps]
  simpa [layout, List.map_replicate, bitToSymbol] using ht

def time (old source : Nat) : Nat := 2 * old + source * (2 * source + 6) + 8

/-- Replacement does not specialize the finite control to either value. -/
theorem run (old source : Nat) (later : List Symbol) :
    ∃ k output, k ≤ time old source ∧
      steps machine ⟨.running machine.start, layout old source later⟩ k = ⟨.halted .accept, output⟩ ∧
      TapeEquiv output (layout source source later) := by
  let c := steps loadMachine ⟨.running loadMachine.start, erasedTape old source later⟩ (source * (2 * source + 6) + 4)
  have he := steps_TapeEquiv loadMachine (.running loadMachine.start) (erased_equiv old source later)
    (source * (2 * source + 6) + 4)
  rw [load_exact] at he
  have hc : c = ⟨.halted .accept, c.tape⟩ := by
    have hs : c.state = .halted .accept := he.1
    rw [← hs]
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs clearMachine loadMachine _ _ _ (2 * old + 4)
    (source * (2 * source + 6) + 4) .accept (clear_exact old source later) hc
  exact ⟨k, c.tape, by unfold time; omega, ht, he.2⟩

/-- Trailing blank cells from a previous load are accepted by the same routine. -/
theorem run_equiv (old source : Nat) (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (layout old source later)) :
    ∃ k, k ≤ time old source ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .accept ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape (layout source source later) := by
  obtain ⟨k, output, hk, ht, he⟩ := run old source later
  have hh := steps_TapeEquiv machine (.running machine.start) hp k
  rw [ht] at hh
  exact ⟨k, hk, hh.1, hh.2.trans he⟩

theorem code_bound (state : MachineState n) : encodeMachineState state ≤ n + 1 := by
  cases state with
  | running q => have h := q.isLt; simp only [encodeMachineState]; omega
  | halted h => cases h <;> simp [encodeMachineState]

theorem time_bound (old source capacity : Nat) (ho : old ≤ capacity) (hs : source ≤ capacity) :
    time old source ≤ 4 * (capacity + 3) * (capacity + 3) := by
  have hm := Nat.mul_le_mul hs (show 2 * source + 6 ≤ 2 * capacity + 6 by omega)
  unfold time
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, Nat.mul_comm] at hm ⊢
  simp only [← Nat.mul_assoc] at hm ⊢
  omega

/-- The existing state encoding, including accept `n` and reject `n+1`, is
    loadable within a bound independent of the old and next control states. -/
theorem encoded_run (old next : MachineState n) (later : List Symbol) (input : Tape)
    (hp : TapeEquiv input (layout (encodeMachineState old) (encodeMachineState next) later)) :
    ∃ k, k ≤ 4 * (n + 4) * (n + 4) ∧
      (steps machine ⟨.running machine.start, input⟩ k).state = .halted .accept ∧
      TapeEquiv (steps machine ⟨.running machine.start, input⟩ k).tape
        (layout (encodeMachineState next) (encodeMachineState next) later) := by
  obtain ⟨k, hk, hs, ht⟩ := run_equiv (encodeMachineState old) (encodeMachineState next) later input hp
  have hb := time_bound (encodeMachineState old) (encodeMachineState next) (n + 1) (code_bound old) (code_bound next)
  exact ⟨k, Nat.le_trans hk (by simpa only [Nat.add_assoc] using hb), hs, ht⟩

end PNP.TM.StateRegister
