import PNP.Complexity.WindowHead
import PNP.TM.IndexedTapeStep

/-!
# Position-register representation of a clock-bounded tape window

The representation relates the physical unary register and data to an actual
semantic tape. Before the replay clock expires, every fixed write/move action
has an accepting 73-state execution preserving that representation. The raw
initializer supplies the semantic window, but installing the register and
dispatching from an on-tape decoded transition remain separate obligations.
-/

namespace PNP.Complexity.WindowRegister

open PNP.Strings PNP.TM UniversalBoundedNP

/-- `before` is the interior part of the semantic left list. Physical older
    workspace can retain the clock and description independently of the index. -/
def Represents (capacity : Nat) (older semanticOlder : List Symbol) (semantic physical : Tape) : Prop :=
  ∃ spare before, spare + before.length = capacity ∧
    semantic.left = before ++ .mark :: semanticOlder ∧
    physical = IndexedTapeStep.encode spare before semantic.head semantic.right older

theorem view_represents (spare : Nat) (before : List Symbol) (s : Symbol)
    (after older semanticOlder : List Symbol) :
    Represents (spare + before.length) older semanticOlder
      (IndexedTapeStep.view before s after semanticOlder)
      (IndexedTapeStep.encode spare before s after older) := ⟨spare, before, rfl, rfl, rfl⟩

theorem index_agrees {capacity : Nat} {older semanticOlder : List Symbol} {semantic physical : Tape}
    (h : Represents capacity older semanticOlder semantic physical) :
    ∃ spare, spare + headOffset semanticOlder semantic = capacity ∧
      physical = IndexedTapeStep.encode spare
        (semantic.left.take (headOffset semanticOlder semantic)) semantic.head semantic.right older := by
  obtain ⟨spare, before, hc, hL, hp⟩ := h
  have ho := headOffset_of_frame semanticOlder before semantic hL
  refine ⟨spare, by rwa [ho], ?_⟩
  simpa only [ho, hL, List.take_left] using hp

theorem initial (input : BitString) (clock : Nat) (older semanticOlder later : List Symbol) :
    Represents (2 * clock + 1) older semanticOlder (TapeWindow.tape input clock semanticOlder later)
      (PositionRegister.layout clock (clock + 1) older
        (List.replicate (clock + 1) .blank ++ input.map bitToSymbol ++
          List.replicate (clock + 1) .blank ++ .mark :: later)) := by
  refine ⟨clock, List.replicate (clock + 1) .blank, by simp; omega, ?_, ?_⟩
  · cases input <;> rfl
  · have hR : (TapeWindow.tape input clock semanticOlder later).head ::
        (TapeWindow.tape input clock semanticOlder later).right =
        input.map bitToSymbol ++ List.replicate (clock + 1) .blank ++ .mark :: later := by
      cases input <;> rfl
    simp only [IndexedTapeStep.encode, List.length_replicate, List.reverse_replicate, hR, List.append_assoc]

/-- Execute a fixed write/move on any represented tape whose index has spare
    capacity on both sides and whose right list is nonempty. -/
theorem write_move {capacity : Nat} {older semanticOlder : List Symbol} {semantic physical : Tape}
    (h : Represents capacity older semanticOlder semantic physical)
    (hlo : 0 < headOffset semanticOlder semantic)
    (hhi : headOffset semanticOlder semantic < capacity) (hr : semantic.right ≠ [])
    (f : Symbol → Symbol) (d : Direction) :
    ∃ k output, k ≤ IndexedTapeStep.time (headOffset semanticOlder semantic) ∧
      steps (IndexedTapeStep.machine f d) ⟨.running (IndexedTapeStep.machine f d).start, physical⟩ k =
        ⟨.halted .accept, output⟩ ∧
      Represents capacity older semanticOlder (applyMove (semantic.write (f semantic.head)) d) output := by
  obtain ⟨spare, before, hc, hL, hp⟩ := h
  have ho := headOffset_of_frame semanticOlder before semantic hL
  have hb : before ≠ [] := by intro he; simp only [he, List.length_nil] at ho; omega
  have hs : 0 < spare := by omega
  have hf : IndexedTapeStep.Fits d spare before semantic.right := by
    cases d with
    | left => exact hb
    | right => exact ⟨hs, hr⟩
    | stay => trivial
  have hv : IndexedTapeStep.view before semantic.head semantic.right semanticOlder = semantic := by
    cases semantic
    simp only [IndexedTapeStep.view, SegmentScan.fromRight]
    simp only at hL
    rw [hL]
  obtain ⟨k, spare', before', s', after', hk, hcap, hview, ht⟩ :=
    IndexedTapeStep.run_represented f d spare before semantic.head semantic.right older semanticOlder hf
  refine ⟨k, IndexedTapeStep.encode spare' before' s' after' older, by rwa [ho], ?_, ?_⟩
  · rwa [hp]
  · have he := view_represents spare' before' s' after' older semanticOlder
    rwa [hcap, hc, hview, hv] at he

/-- Every genuine replay prefix strictly before the clock has room for each
    of the three moves. The right tape contains protected padding/boundary. -/
theorem replay_ready (M : EffNTM n) (input : BitString) (clock : Nat)
    (semanticOlder later : List Symbol) (cs : ChoiceSeq) (hc : cs.length < clock) :
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs
    0 < headOffset semanticOlder c.tape ∧ headOffset semanticOlder c.tape < 2 * clock + 1 ∧
      c.tape.right ≠ [] := by
  have hh := window_head_range M input clock semanticOlder later cs (by omega)
  have he := (window_replay M input clock semanticOlder later cs (by omega)).2.2
  obtain ⟨before, after, hL, hR, _, _⟩ := he
  refine ⟨by omega, by omega, ?_⟩
  rw [hR]
  simp

/-- Prepared write/move execution for the actual replay tape. This theorem
    uses the supplied physical representation; it does not allocate it. -/
theorem replay_write_move (M : EffNTM n) (input : BitString) (clock : Nat)
    (older semanticOlder later : List Symbol) (cs : ChoiceSeq) (hc : cs.length < clock)
    (physical : Tape)
    (hp : Represents (2 * clock + 1) older semanticOlder
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs).tape physical)
    (f : Symbol → Symbol) (d : Direction) :
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs
    ∃ k output, k ≤ IndexedTapeStep.time (headOffset semanticOlder c.tape) ∧
      steps (IndexedTapeStep.machine f d) ⟨.running (IndexedTapeStep.machine f d).start, physical⟩ k =
        ⟨.halted .accept, output⟩ ∧
      Represents (2 * clock + 1) older semanticOlder (applyMove (c.tape.write (f c.tape.head)) d) output := by
  have hh := replay_ready M input clock semanticOlder later cs hc
  exact write_move hp hh.1 hh.2.1 hh.2.2 f d

/-- Specialize to a transition that the effective NTM actually selects.
    The next state is supplied only by the semantic `choiceStep`: this TM
    carries out its tape action, not the universal control-state update. -/
theorem selected_tape_action (M : EffNTM n) (input : BitString) (clock : Nat)
    (older semanticOlder later : List Symbol) (cs : ChoiceSeq) (hc : cs.length < clock)
    (physical : Tape) (q : Fin n) (choice : Nat) (tr : Transition n)
    (hs : (M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs).state = .running q)
    (ht : (M.choices q
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs).tape.head)[choice]? = some tr)
    (hp : Represents (2 * clock + 1) older semanticOlder
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs).tape physical) :
    let c := M.runChoices ⟨.running M.start, TapeWindow.tape input clock semanticOlder later⟩ cs
    ∃ k output, k ≤ IndexedTapeStep.time (headOffset semanticOlder c.tape) ∧
      steps (IndexedTapeStep.machine (fun _ => tr.write) tr.move)
        ⟨.running (IndexedTapeStep.machine (fun _ => tr.write) tr.move).start, physical⟩ k =
        ⟨.halted .accept, output⟩ ∧
      Represents (2 * clock + 1) older semanticOlder (M.choiceStep c choice).tape output := by
  have hh := replay_write_move M input clock older semanticOlder later cs hc physical hp (fun _ => tr.write) tr.move
  simpa only [EffNTM.choiceStep, hs, Tape.read, ht] using hh

theorem parsed_action_time {encoded input : BitString} {M : EffNTM n} {clock : Nat}
    (hp : instanceCode.parse encoded = some ((⟨n, M⟩, input, clock), []))
    (older later : List Symbol) (cs : ChoiceSeq) (hc : cs.length ≤ clock) :
    IndexedTapeStep.time (headOffset older
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs).tape) ≤
        40 * encoded.length * encoded.length + 88 * encoded.length + 51 := by
  have hh := (window_head_range M input clock older later cs hc).2.2.2
  have hs := instanceCode.parsed_length hp
  rw [instance_encode_length] at hs
  simp only [List.length_nil] at hs
  have ho : headOffset older
      (M.runChoices ⟨.running M.start, TapeWindow.tape input clock older later⟩ cs).tape ≤ 2 * encoded.length + 1 := by omega
  have hm := IndexedTapeStep.time_mono ho
  have he : IndexedTapeStep.time (2 * encoded.length + 1) =
      40 * encoded.length * encoded.length + 88 * encoded.length + 51 := by
    rw [IndexedTapeStep.time_eq]
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    simp only [← Nat.mul_assoc]
    omega
  rwa [he] at hm

end PNP.Complexity.WindowRegister
