import PNP.TM.RemoteCounter
import PNP.TM.Subroutine

/-! Compare an exterior unary choice index with a counted list's unary
header inside a binary master. The preceding bit is zero. Success restores
the index and returns to the header; equality and larger indices reject
at its terminator without scanning the unneeded exterior index tail. -/

namespace PNP.TM.StrictChoiceGuard

open PNP.Strings SegmentScan

def embed (q : Fin 13) : Fin 16 := ⟨1 + q.val, by omega⟩
def resume : HaltState → MachineState 16
  | .accept => .running 14
  | .reject => .running 15

def machine : TM 16 where
  start := 0
  transition := fun q s =>
    if h : 0 < q.val ∧ q.val < 14 then
      let tr := RemoteCounter.machine.transition ⟨q.val - 1, by omega⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match q.val, s with
      | 0, .one => ⟨.running (embed RemoteCounter.machine.start), .one, .stay⟩
      | 14, .one => ⟨.running 0, .one, .right⟩
      | 15, .one => ⟨.running 15, .one, .left⟩
      | 15, .zero => ⟨.halted .accept, .zero, .right⟩
      | _, s => ⟨.halted .reject, s, .stay⟩

theorem counter_transition (q : Fin 13) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (RemoteCounter.machine.transition q s).nextState,
        (RemoteCounter.machine.transition q s).write, (RemoteCounter.machine.transition q s).move⟩ := by
  simp [machine, embed, show 0 < 1 + q.val by omega, show 1 + q.val < 14 by omega]

def layout (before : BitString) (used remaining count : Nat) (older rest : List Symbol) : Tape :=
  RemoteCounter.layout (before ++ List.replicate used true) used remaining older
    (List.replicate count .one ++ .zero :: rest)

def input (before : BitString) (index count : Nat) (older rest : List Symbol) : Tape :=
  layout (before ++ [false]) 0 index count older rest

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

/-- Each matched header/index pair leaves all master bits unchanged. -/
theorem pairs (before : BitString) (count used remaining suffix : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * count * count + 2 * before.length * count + 4 * used * count + 5 * count ∧
      steps machine ⟨.running 0, layout before used (count + remaining) (count + suffix) older rest⟩ k =
        ⟨.running 0, layout before (used + count) remaining suffix older rest⟩ := by
  induction count generalizing used with
  | zero => exact ⟨0, by simp, by simp [steps]⟩
  | succ count ih =>
    have h0 : steps machine ⟨.running 0, RemoteCounter.layout (before ++ List.replicate used true)
        used (count + remaining + 1) older (.one :: (List.replicate (count + suffix) .one ++ .zero :: rest))⟩ 1 =
        ⟨.running (embed RemoteCounter.machine.start), RemoteCounter.layout (before ++ List.replicate used true)
          used (count + remaining + 1) older (.one :: (List.replicate (count + suffix) .one ++ .zero :: rest))⟩ := rfl
    have hc := RemoteCounter.consume true (before ++ List.replicate used true) used (count + remaining) older
      (List.replicate (count + suffix) .one ++ .zero :: rest)
    obtain ⟨a, ha, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine embed resume counter_transition _ _ _ .accept hc
    have h2 := step_right machine 14 .one .one (.running 0)
      (((before ++ List.replicate used true).map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame (used + 1) (count + remaining) older)
      (List.replicate (count + suffix) .one ++ .zero :: rest) rfl
    obtain ⟨b, hb, h3⟩ := ih (used + 1)
    have ht : steps machine ⟨.running 0, layout before used (count + 1 + remaining) (count + 1 + suffix) older rest⟩
        (1 + a + 1) = ⟨.running 0, layout before (used + 1) (count + remaining) (count + suffix) older rest⟩ := by
      have hs := chain (chain h0 h1) (j := 1) h2
      simp only [RemoteCounter.layout, List.map_append, List.reverse_append, List.map_replicate,
        List.reverse_replicate, bitToSymbol, List.append_assoc] at hs
      simp only [layout, RemoteCounter.layout, List.map_append, List.reverse_append, List.map_replicate,
        List.reverse_replicate, bitToSymbol, List.append_assoc]
      simpa only [show count + 1 + remaining = count + remaining + 1 by omega,
        show count + 1 + suffix = count + suffix + 1 by omega, List.replicate_succ, List.cons_append] using hs
    refine ⟨1 + a + 1 + b, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate] at ha
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hb ⊢
      omega
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using chain ht h3

theorem rewind_run (used : Nat) (older rest : List Symbol) :
    steps machine ⟨.running 15, fromRight (List.replicate used .one ++ .zero :: older) (.one :: rest)⟩
      (used + 2) = ⟨.halted .accept, fromRight (.zero :: older) (List.replicate (used + 1) .one ++ rest)⟩ := by
  have h0 := step_left machine 15 .one .one (.running 15) (List.replicate used .one ++ .zero :: older) rest rfl
  have h1 := scan_left machine 15 id (List.replicate used .one) (.zero :: older) (.one :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_right machine 15 .zero .zero (.halted .accept) older (List.replicate used .one ++ .one :: rest) rfl
  have ht := chain (chain (i := 1) h0 h1) (j := 1) h2
  have he : List.replicate used Symbol.one ++ .one :: rest = List.replicate (used + 1) .one ++ rest := by
    rw [List.replicate_succ']; simp
  simpa only [he, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

/-- Counter exhaustion on a header one proves strict inequality. -/
theorem finish (before : BitString) (used count : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * (before.length + 1) + 5 * used + 8 ∧
      steps machine ⟨.running 0, layout (before ++ [false]) used 0 (count + 1) older rest⟩ k =
        ⟨.halted .accept, input before used (used + (count + 1)) older rest⟩ := by
  let P := before ++ [false] ++ List.replicate used true
  let R := List.replicate count Symbol.one ++ .zero :: rest
  have h0 : steps machine ⟨.running 0, RemoteCounter.layout P used 0 older (.one :: R)⟩ 1 =
      ⟨.running (embed RemoteCounter.machine.start), RemoteCounter.layout P used 0 older (.one :: R)⟩ := rfl
  have hc := RemoteCounter.empty true P used older R
  obtain ⟨a, ha, h1⟩ := Subroutine.bounded_run RemoteCounter.machine machine embed resume counter_transition _ _ _ .reject hc
  have h2 := rewind_run used ((before.map bitToSymbol).reverse ++ .mark :: RemoteCounter.frame 0 used older) R
  have ht := chain (chain h0 h1) (j := used + 2) (by
    simpa only [P, RemoteCounter.layout, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
      List.map_replicate, List.reverse_replicate, bitToSymbol, List.reverse_cons, List.reverse_nil,
      List.append_assoc, List.singleton_append, List.nil_append, resume] using h2)
  refine ⟨1 + a + (used + 2), ?_, ?_⟩
  · simp [P] at ha; omega
  · have he : List.replicate (used + 1) Symbol.one ++ (List.replicate count .one ++ .zero :: rest) =
        List.replicate (used + (count + 1)) .one ++ .zero :: rest := by
      rw [← List.append_assoc, List.replicate_append_replicate]
      congr 2 <;> omega
    simp only [R, he] at ht
    simp only [input, layout, RemoteCounter.layout, P, List.map_append, List.reverse_append,
      List.map_cons, List.map_nil, List.map_replicate, List.reverse_replicate, bitToSymbol,
      List.reverse_cons, List.reverse_nil, List.append_assoc, List.singleton_append,
      List.nil_append, List.replicate_zero, List.append_nil] at ht ⊢
    simpa only [List.replicate_succ, List.cons_append] using ht

theorem valid (before : BitString) (index count : Nat) (older rest : List Symbol) (h : index < count) :
    ∃ k, k ≤ 2 * index * index + 2 * (before.length + 1) * (index + 1) + 10 * index + 8 ∧
      steps machine ⟨.running machine.start, input before index count older rest⟩ k =
        ⟨.halted .accept, input before index count older rest⟩ := by
  obtain ⟨a, ha, h0⟩ := pairs (before ++ [false]) index 0 0 (count - index) older rest
  obtain ⟨b, hb, h1⟩ := finish before index (count - index - 1) older rest
  have hd : count - index - 1 + 1 = count - index := by omega
  have hc : index + (count - index) = count := by omega
  simp only [hd, hc] at h1
  simp only [Nat.zero_add, Nat.add_zero, hc] at h0
  refine ⟨a + b, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil] at ha
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc] at ha hb ⊢
    omega
  · simpa [input, machine, hc] using chain h0 h1

/-- Equality is rejected as well as larger indices. The error exit need
not restore the spent index cells, and never reads the list payload. -/
theorem invalid (before : BitString) (count excess : Nat) (older rest : List Symbol) :
    ∃ k, k ≤ 2 * count * count + 2 * (before.length + 1) * count + 5 * count + 1 ∧
      steps machine ⟨.running machine.start, input before (count + excess) count older rest⟩ k =
        ⟨.halted .reject, layout (before ++ [false]) count excess 0 older rest⟩ := by
  obtain ⟨a, ha, h0⟩ := pairs (before ++ [false]) count 0 excess 0 older rest
  simp only [Nat.zero_add, Nat.add_zero] at h0
  have h1 : steps machine ⟨.running 0, layout (before ++ [false]) count excess 0 older rest⟩ 1 =
      ⟨.halted .reject, layout (before ++ [false]) count excess 0 older rest⟩ := rfl
  refine ⟨a + 1, by simpa using Nat.add_le_add_right ha 1, ?_⟩
  simpa [input, machine] using chain h0 h1

end PNP.TM.StrictChoiceGuard
