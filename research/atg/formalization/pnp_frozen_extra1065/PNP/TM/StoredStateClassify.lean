import PNP.TM.RemoteCounter
import PNP.TM.Subroutine

/-! Compare the exterior unary state code with the master's first unary
header. On valid codes, restore both fields and return to the header's
first bit with one of three running control tags. No simulated tape action
is performed, so this classifier belongs before transition selection. -/

namespace PNP.TM.StoredStateClassify

open PNP.Strings SegmentScan

inductive Class where
  | running | accepting | rejecting
  deriving DecidableEq, Repr

def tag : Class → Fin 3
  | .running => 0
  | .accepting => 1
  | .rejecting => 2

def rewind (c : Class) : Fin 35 := ⟨29 + (tag c).val, by have := (tag c).isLt; omega⟩
def done (c : Class) : Fin 35 := ⟨32 + (tag c).val, by have := (tag c).isLt; omega⟩
def embed (tail : Bool) (q : Fin 13) : Fin 35 := ⟨(if tail then 13 else 0) + q.val, by cases tail <;> simp <;> omega⟩
def resume (tail : Bool) : HaltState → MachineState 35
  | .accept => if tail then .halted .reject else .running 26
  | .reject => .running (if tail then 28 else 27)

def machine : TM 35 where
  start := 0
  transition := fun q s =>
    if h : q.val < 13 then
      let tr := RemoteCounter.machine.transition ⟨q.val, h⟩ s
      ⟨Subroutine.mapState (embed false) (resume false) tr.nextState, tr.write, tr.move⟩
    else if h' : q.val < 26 then
      let tr := RemoteCounter.machine.transition ⟨q.val - 13, by omega⟩ s
      ⟨Subroutine.mapState (embed true) (resume true) tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
      | 26, .one => ⟨.running 0, .one, .right⟩
      | 26, .zero => ⟨.running 13, .zero, .stay⟩
      | 27, .one => ⟨.running (rewind .running), .one, .left⟩
      | 27, .zero => ⟨.running (rewind .accepting), .zero, .left⟩
      | 28, .zero => ⟨.running (rewind .rejecting), .zero, .left⟩
      | 29, .one => ⟨.running 29, .one, .left⟩
      | 30, .one => ⟨.running 30, .one, .left⟩
      | 31, .one => ⟨.running 31, .one, .left⟩
      | 29, .mark => ⟨.running (done .running), .mark, .right⟩
      | 30, .mark => ⟨.running (done .accepting), .mark, .right⟩
      | 31, .mark => ⟨.running (done .rejecting), .mark, .right⟩
      | _, s => ⟨.halted .reject, s, .stay⟩

theorem counter_transition (tail : Bool) (q : Fin 13) (s : Symbol) :
    machine.transition (embed tail q) s =
      ⟨Subroutine.mapState (embed tail) (resume tail) (RemoteCounter.machine.transition q s).nextState,
        (RemoteCounter.machine.transition q s).write, (RemoteCounter.machine.transition q s).move⟩ := by
  cases tail
  · simp [machine, embed, q.isLt]
  · simp [machine, embed, show ¬ 13 + q.val < 13 by omega, show 13 + q.val < 26 by omega]

def layout (used remaining count : Nat) (older rest : List Symbol) : Tape :=
  RemoteCounter.layout (List.replicate used true) used remaining older
    (List.replicate count .one ++ .zero :: rest)

def input (count state : Nat) (older rest : List Symbol) : Tape := layout 0 state count older rest

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

/-- Consume matched state/header ones, leaving the master unchanged. -/
theorem pairs (count used remaining suffix : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * count * count + 4 * used * count + 4 * count ∧
      steps machine ⟨.running 0, layout used (count + remaining) (count + suffix) older rest⟩ k =
        ⟨.running 0, layout (used + count) remaining suffix older rest⟩ := by
  induction count generalizing used with
  | zero => exact ⟨0, by simp, by simp [steps]⟩
  | succ count ih =>
    have h0 := RemoteCounter.consume true (List.replicate used true) used (count + remaining) older
      (List.replicate (count + suffix) .one ++ .zero :: rest)
    obtain ⟨a, ha, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine (embed false) (resume false)
      (counter_transition false) _ _ _ .accept h0
    have h2 := step_right machine 26 .one .one (.running 0)
      (((List.replicate used true).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame (used + 1) (count + remaining) older)
      (List.replicate (count + suffix) .one ++ .zero :: rest) (by rfl)
    obtain ⟨b, hb, h3⟩ := ih (used + 1)
    have hc : steps machine ⟨.running 0, layout used (count + 1 + remaining) (count + 1 + suffix) older rest⟩
        (a + 1) = ⟨.running 0, layout (used + 1) (count + remaining) (count + suffix) older rest⟩ := by
      have hs := chain (k := 1) h1 h2
      simp only [RemoteCounter.layout, List.map_replicate, List.reverse_replicate, bitToSymbol] at hs
      simp only [layout, RemoteCounter.layout, List.map_replicate, List.reverse_replicate, bitToSymbol]
      simpa only [resume, embed, RemoteCounter.machine, Nat.zero_add, Bool.false_eq_true, ↓reduceIte,
        show count + 1 + remaining = count + remaining + 1 by omega,
        show count + 1 + suffix = count + suffix + 1 by omega, List.replicate_succ, List.cons_append]
        using hs
    refine ⟨a + 1 + b, ?_, ?_⟩
    · simp only [List.length_replicate] at ha
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hb ⊢
      omega
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using chain hc h3

/-- Return across the already visited unary header prefix. -/
theorem rewind_run (c : Class) (used : Nat) (state : List Symbol) (rest : List Symbol) :
    steps machine ⟨.running (rewind c), fromLeft (List.replicate used .one ++ .mark :: state) rest⟩
      (used + 1) = ⟨.running (done c), fromRight (.mark :: state) (List.replicate used .one ++ rest)⟩ := by
  have h0 := scan_left machine (rewind c) id (List.replicate used .one) (.mark :: state) rest (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases c <;> rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_right machine (rewind c) .mark .mark (.running (done c)) state
    (List.replicate used .one ++ rest) (by cases c <;> rfl)
  simpa only [List.length_replicate, List.map_id, List.reverse_replicate] using chain (k := 1) h0 h1

/-- The exhausted comparison counter is restored by the callee. The source
bit distinguishes a running state from the accepting code. -/
theorem finish (b : Bool) (used : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 5 * used + 7 ∧
      steps machine ⟨.running 0, RemoteCounter.layout (List.replicate used true) used 0 older
        (bitToSymbol b :: rest)⟩ k =
        ⟨.running (done (if b then .running else .accepting)),
          fromRight (.mark :: RemoteCounter.frame 0 used older)
            (List.replicate used .one ++ bitToSymbol b :: rest)⟩ := by
  have h0 := RemoteCounter.empty b (List.replicate used true) used older rest
  obtain ⟨a, ha, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine (embed false) (resume false)
    (counter_transition false) _ _ _ .reject h0
  have h2 := step_left machine 27 (bitToSymbol b) (bitToSymbol b)
    (.running (rewind (if b then .running else .accepting)))
    (((List.replicate used true).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame 0 used older) rest
    (by cases b <;> rfl)
  have h3 := rewind_run (if b then .running else .accepting) used (RemoteCounter.frame 0 used older)
    (bitToSymbol b :: rest)
  refine ⟨a + 1 + (used + 1), ?_, ?_⟩
  · simp only [List.length_replicate] at ha; omega
  · simpa [List.map_replicate, List.reverse_replicate, bitToSymbol, resume, embed,
      RemoteCounter.machine, RemoteCounter.layout] using
      chain (chain (k := 1) h1 h2) (by simpa [List.map_replicate, List.reverse_replicate, bitToSymbol] using h3)

theorem running (count state : Nat) (older rest : List Symbol) (h : state < count) :
    ∃ k, k ≤ 2 * state * state + 9 * state + 7 ∧
      steps machine ⟨.running machine.start, input count state older rest⟩ k =
        ⟨.running (done .running), input count state older rest⟩ := by
  obtain ⟨a, ha, h0⟩ := pairs state 0 0 (count - state) older rest
  obtain ⟨b, hb, h1⟩ := finish true state older (List.replicate (count - state - 1) .one ++ .zero :: rest)
  have hl : Symbol.one :: (List.replicate (count - state - 1) .one ++ .zero :: rest) =
      List.replicate (count - state) .one ++ .zero :: rest := by
    have hn : count - state - 1 + 1 = count - state := by omega
    rw [← List.cons_append, ← List.replicate_succ, hn]
  simp only [bitToSymbol, ↓reduceIte, hl] at h1
  have hc : state + (count - state) = count := by omega
  refine ⟨a + b, by omega, ?_⟩
  have hp : steps machine ⟨.running 0, input count state older rest⟩ a =
      ⟨.running 0, layout state 0 (count - state) older rest⟩ := by
    simpa [hc, input] using h0
  have hf := chain hp h1
  rw [← List.append_assoc, List.replicate_append_replicate, hc] at hf
  simpa [input, layout, RemoteCounter.layout, List.map_replicate, List.reverse_replicate, machine] using hf

theorem accepting (count : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * count * count + 9 * count + 7 ∧
      steps machine ⟨.running machine.start, input count count older rest⟩ k =
        ⟨.running (done .accepting), input count count older rest⟩ := by
  obtain ⟨a, ha, h0⟩ := pairs count 0 0 0 older rest
  obtain ⟨b, hb, h1⟩ := finish false count older rest
  refine ⟨a + b, by omega, ?_⟩
  simpa [input, layout, RemoteCounter.layout, RemoteCounter.frame, List.map_replicate,
    List.reverse_replicate, bitToSymbol, machine] using
    chain h0 (by simpa [layout, bitToSymbol] using h1)

/-- One unmatched state cell is the rejecting code. A second call checks
that it is the last one and restores the complete exterior state. -/
theorem rejecting (count : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * count * count + 13 * count + 15 ∧
      steps machine ⟨.running machine.start, input count (count + 1) older rest⟩ k =
        ⟨.running (done .rejecting), input count (count + 1) older rest⟩ := by
  obtain ⟨a, ha, h0⟩ := pairs count 0 1 0 older rest
  have hconsume := RemoteCounter.consume false (List.replicate count true) count 0 older rest
  obtain ⟨b, hb, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine (embed false) (resume false)
    (counter_transition false) _ _ _ .accept hconsume
  have h2 : steps machine ⟨.running 26, RemoteCounter.layout (List.replicate count true) (count + 1) 0 older (.zero :: rest)⟩ 1 =
      ⟨.running (embed true RemoteCounter.machine.start), RemoteCounter.layout (List.replicate count true) (count + 1) 0 older (.zero :: rest)⟩ := by rfl
  have hempty := RemoteCounter.empty false (List.replicate count true) (count + 1) older rest
  obtain ⟨c, hc, h3⟩ := Subroutine.bounded_run RemoteCounter.machine machine (embed true) (resume true)
    (counter_transition true) _ _ _ .reject hempty
  have h4 := step_left machine 28 .zero .zero (.running (rewind .rejecting))
    (((List.replicate count true).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame 0 (count + 1) older) rest (by rfl)
  have h5 := rewind_run .rejecting count (RemoteCounter.frame 0 (count + 1) older) (.zero :: rest)
  have hs := chain h0 (by simpa [layout, bitToSymbol, resume, embed, RemoteCounter.machine] using h1)
  have ht := chain (chain hs h2) h3
  have hu := chain (k := count + 1) (chain (k := 1) ht h4) (by simpa only [List.map_replicate, List.reverse_replicate, bitToSymbol] using h5)
  refine ⟨a + b + 1 + c + 1 + (count + 1), ?_, ?_⟩
  · simp only [List.length_replicate] at hb hc; omega
  · simpa [input, layout, RemoteCounter.layout, RemoteCounter.frame, List.map_replicate,
      List.reverse_replicate, bitToSymbol, resume, embed, RemoteCounter.machine, machine] using hu

/-- An out-of-range but well-framed code is rejected after finding two
unmatched ones. Its spent counter need not be restored on this error exit. -/
theorem invalid (count excess : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * count * count + 12 * count + 13 ∧
      steps machine ⟨.running machine.start, input count (count + (excess + 2)) older rest⟩ k =
        ⟨.halted .reject, RemoteCounter.layout (List.replicate count true) (count + 2) excess older (.zero :: rest)⟩ := by
  obtain ⟨a, ha, h0⟩ := pairs count 0 (excess + 2) 0 older rest
  have hconsume := RemoteCounter.consume false (List.replicate count true) count (excess + 1) older rest
  obtain ⟨b, hb, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine (embed false) (resume false)
    (counter_transition false) _ _ _ .accept hconsume
  have h2 : steps machine ⟨.running 26, RemoteCounter.layout (List.replicate count true) (count + 1) (excess + 1) older (.zero :: rest)⟩ 1 =
      ⟨.running (embed true RemoteCounter.machine.start), RemoteCounter.layout (List.replicate count true) (count + 1) (excess + 1) older (.zero :: rest)⟩ := by rfl
  have hlast := RemoteCounter.consume false (List.replicate count true) (count + 1) excess older rest
  obtain ⟨c, hc, h3⟩ := Subroutine.bounded_run RemoteCounter.machine machine (embed true) (resume true)
    (counter_transition true) _ _ _ .accept hlast
  have hs := chain h0 (by simpa [layout, bitToSymbol, resume, embed, RemoteCounter.machine] using h1)
  refine ⟨a + b + 1 + c, ?_, ?_⟩
  · simp only [List.length_replicate] at hb hc; omega
  · simpa [input, resume, embed, machine, Nat.add_assoc] using chain (chain hs h2) h3

/-- These are resumable tags, not acceptance of a simulated computation.
A caller must intercept the appropriate tag before this default error exit. -/
theorem done_step (c : Class) (tape : Tape) :
    step machine ⟨.running (done c), tape⟩ = ⟨.halted .reject, tape⟩ := by
  cases c <;> cases tape <;> rfl

end PNP.TM.StoredStateClassify
