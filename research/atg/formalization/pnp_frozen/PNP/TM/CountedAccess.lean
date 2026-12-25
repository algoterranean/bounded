import PNP.TM.BinaryBlockSwap
import PNP.TM.TapeBitFlip
import PNP.TM.Subroutine

/-!
# Counted traversal through arbitrary simulated symbols

A marked binary counter moves bodily through the tape. Crossing one data
cell changes one counter bit from one to zero; it preserves that data cell
and every other cell. The counter, rather than data delimiters, controls the
distance. Reflection and bit exchange give the restoring return operation.
The counter block is supplied; preparing or updating its numerical value is
a separate operation.
-/

namespace PNP.TM.CountedAccess

open PNP.Strings SegmentScan

def counter (remaining used : Nat) : BitString :=
  List.replicate remaining true ++ List.replicate used false

def layout (remaining used : Nat) (left right : List Symbol) : Tape :=
  BinaryBlockSwap.rightTape (counter remaining used) left right

theorem layout_eq (remaining used : Nat) (left right : List Symbol) :
    layout remaining used left right = fromRight
      (List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: left) (.mark :: right) := by
  simp only [layout, BinaryBlockSwap.rightTape, counter, List.map_append, List.map_replicate,
    List.reverse_append, List.reverse_replicate, bitToSymbol, List.append_assoc]

def embed (q : Fin 26) : Fin 30 := ⟨q.val + 4, by omega⟩
def resume : HaltState → MachineState 30
  | .accept => .running 0
  | .reject => .halted .reject

def machine : TM 30 where
  start := 0
  transition := fun q s =>
    if hq : q.val < 4 then
      match q.val, s with
      | 0, .mark => ⟨.running 1, .mark, .left⟩
      | 1, .zero => ⟨.running 1, .zero, .left⟩
      | 1, .one => ⟨.running 2, .zero, .right⟩
      | 1, .mark => ⟨.running 3, .mark, .right⟩
      | 2, .zero => ⟨.running 2, .zero, .right⟩
      | 2, .mark => ⟨.running (embed 0), .mark, .stay⟩
      | 3, .zero => ⟨.running 3, .zero, .right⟩
      | 3, .mark => ⟨.halted .accept, .mark, .stay⟩
      | _, s => ⟨.halted .reject, s, .stay⟩
    else
      let tr := BinaryBlockSwap.machine.transition ⟨q.val - 4, by omega⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩

private theorem embed_transition (q : Fin 26) (s : Symbol) :
    machine.transition (embed q) s =
      ⟨Subroutine.mapState embed resume (BinaryBlockSwap.machine.transition q s).nextState,
        (BinaryBlockSwap.machine.transition q s).write, (BinaryBlockSwap.machine.transition q s).move⟩ := by
  simp only [machine, embed, show ¬ q.val + 4 < 4 by omega, ↓reduceDIte, Nat.add_sub_cancel]

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem decrement_exact (remaining used : Nat) (left right : List Symbol) :
    steps machine ⟨.running 0, layout (remaining + 1) used left right⟩ (2 * used + 3) =
      ⟨.running (embed 0), layout remaining (used + 1) left right⟩ := by
  let A := List.replicate remaining Symbol.one ++ .mark :: left
  let Z := List.replicate used Symbol.zero
  have h0 := step_left machine 0 .mark .mark (.running 1) (Z ++ .one :: A) right rfl
  have h1 := scan_left machine 1 id Z (.one :: A) (.mark :: right) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 := step_right machine 1 .one .zero (.running 2) A (Z ++ .mark :: right) rfl
  have h3 := scan_right machine 2 id Z (.zero :: A) (.mark :: right) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h4 : step machine ⟨.running 2, fromRight (Z ++ .zero :: A) (.mark :: right)⟩ =
      ⟨.running (embed 0), fromRight (Z ++ .zero :: A) (.mark :: right)⟩ := rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, Z] at h1 h3
  have ht := chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4
  have htime : 1 + used + 1 + used + 1 = 2 * used + 3 := by omega
  have hz : Z ++ .zero :: A = List.replicate (used + 1) .zero ++ A := by
    simp only [Z, List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [hz] at ht
  simpa only [htime, layout_eq, List.replicate_succ, List.append_assoc, List.cons_append, A, Z] using ht

theorem consume_run (remaining used : Nat) (s : Symbol) (left right : List Symbol) :
    ∃ k, k ≤ 4 * remaining + 6 * used + 13 ∧
      steps machine ⟨.running 0, layout (remaining + 1) used left (s :: right)⟩ k =
        ⟨.running 0, layout remaining (used + 1) (s :: left) right⟩ := by
  obtain ⟨j, hj, ht⟩ := Subroutine.bounded_run BinaryBlockSwap.machine machine embed resume embed_transition
    (layout remaining (used + 1) left (s :: right)) (layout remaining (used + 1) (s :: left) right)
    (4 * (counter remaining (used + 1)).length + 6) .accept
    (BinaryBlockSwap.right_exact (counter remaining (used + 1)) s left right)
  refine ⟨2 * used + 3 + j, ?_, chain (decrement_exact remaining used left (s :: right)) ht⟩
  simp only [counter, List.length_append, List.length_replicate] at hj
  omega

theorem finish_exact (used : Nat) (left right : List Symbol) :
    steps machine ⟨.running 0, layout 0 used left right⟩ (2 * used + 3) =
      ⟨.halted .accept, layout 0 used left right⟩ := by
  let Z := List.replicate used Symbol.zero
  have h0 := step_left machine 0 .mark .mark (.running 1) (Z ++ .mark :: left) right rfl
  have h1 := scan_left machine 1 id Z (.mark :: left) (.mark :: right) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 := step_right machine 1 .mark .mark (.running 3) left (Z ++ .mark :: right) rfl
  have h3 := scan_right machine 3 id Z (.mark :: left) (.mark :: right) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h4 : step machine ⟨.running 3, fromRight (Z ++ .mark :: left) (.mark :: right)⟩ =
      ⟨.halted .accept, fromRight (Z ++ .mark :: left) (.mark :: right)⟩ := rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, Z] at h1 h3
  have ht := chain (chain (chain (chain (j := 1) h0 h1) (k := 1) h2) h3) (k := 1) h4
  have htime : 1 + used + 1 + used + 1 = 2 * used + 3 := by omega
  simpa only [htime, layout, BinaryBlockSwap.rightTape, counter, List.replicate_zero, List.nil_append,
    List.map_replicate, List.reverse_replicate, bitToSymbol, Z] using ht

def time (remaining used : Nat) : Nat := remaining * (5 * remaining + 6 * used + 10) + 2 * used + 3

/-- The supplied prefix is traversed by its length, with no restriction on
    its symbols or on either exterior frame. -/
theorem run (word : List Symbol) (used : Nat) (left right : List Symbol) :
    ∃ k, k ≤ time word.length used ∧
      steps machine ⟨.running machine.start, layout word.length used left (word ++ right)⟩ k =
        ⟨.halted .accept, layout 0 (used + word.length) (word.reverse ++ left) right⟩ := by
  induction word generalizing used left with
  | nil => exact ⟨2 * used + 3, by simp [time], by simpa using finish_exact used left right⟩
  | cons s word ih =>
    obtain ⟨i, hi, ht⟩ := consume_run word.length used s left (word ++ right)
    obtain ⟨j, hj, hu⟩ := ih (used + 1) (s :: left)
    refine ⟨i + j, ?_, ?_⟩
    · simp only [time, List.length_cons, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hj ⊢
      omega
    · simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        Nat.add_assoc, Nat.add_comm 1 word.length] using chain ht hu

def leftLayout (remaining used : Nat) (left right : List Symbol) : Tape :=
  BinaryBlockSwap.leftTape (counter remaining used) left right

private theorem reflect_layout (remaining used : Nat) (left right : List Symbol) :
    TapeMirror.tape (TapeBitFlip.tape (layout remaining used left right)) =
      leftLayout used remaining (right.map TapeBitFlip.symbol) (left.map TapeBitFlip.symbol) := by
  simp only [layout_eq, TapeMirror.tape, TapeBitFlip.tape, leftLayout, BinaryBlockSwap.leftTape,
    counter, List.map_append, List.map_replicate, List.map_cons, TapeBitFlip.symbol,
    bitToSymbol, List.append_assoc, fromRight]

def leftMachine : TM 30 := TapeMirror.machine (TapeBitFlip.machine machine)

/-- Undo exactly the consumed portion of the moving counter. The remaining
    ones are retained and each returned-over data symbol keeps its value. -/
theorem left_run (word : List Symbol) (remaining : Nat) (left right : List Symbol) :
    ∃ k, k ≤ time word.length remaining ∧
      steps leftMachine ⟨.running leftMachine.start,
        leftLayout remaining word.length (word.reverse ++ left) right⟩ k =
        ⟨.halted .accept, leftLayout (remaining + word.length) 0 left (word ++ right)⟩ := by
  obtain ⟨k, hk, ht⟩ := run (word.reverse.map TapeBitFlip.symbol) remaining
    (right.map TapeBitFlip.symbol) (left.map TapeBitFlip.symbol)
  have hm := TapeMirror.steps (TapeBitFlip.machine machine)
    (TapeBitFlip.config ⟨.running machine.start, layout (word.reverse.map TapeBitFlip.symbol).length remaining
      (right.map TapeBitFlip.symbol) (word.reverse.map TapeBitFlip.symbol ++ left.map TapeBitFlip.symbol)⟩) k
  rw [TapeBitFlip.steps, ht] at hm
  refine ⟨k, by simpa only [List.length_map, List.length_reverse] using hk, ?_⟩
  simpa only [TapeMirror.config, TapeBitFlip.config, reflect_layout, List.length_map, List.length_reverse,
    List.map_append, TapeBitFlip.list_twice, List.map_reverse, List.reverse_reverse,
    leftMachine] using hm

def editMachine (f : Symbol → Symbol) : TM 4 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, s => ⟨.running 2, f s, .left⟩
    | 2, .mark => ⟨.running 3, .mark, .left⟩
    | 3, .zero => ⟨.running 3, .zero, .left⟩
    | 3, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem edit_exact (f : Symbol → Symbol) (used : Nat) (s : Symbol) (left right : List Symbol) :
    steps (editMachine f) ⟨.running (editMachine f).start, layout 0 used left (s :: right)⟩ (used + 4) =
      ⟨.halted .accept, leftLayout 0 used left (f s :: right)⟩ := by
  let Z := List.replicate used Symbol.zero
  have h0 : steps (editMachine f) ⟨.running (editMachine f).start, layout 0 used left (s :: right)⟩ 3 =
      ⟨.running 3, fromLeft (Z ++ .mark :: left) (.mark :: f s :: right)⟩ := by
    rw [layout_eq]
    simp only [List.replicate_zero, List.append_nil]
    cases used <;> rfl
  have h1 := scan_left (editMachine f) 3 id Z (.mark :: left) (.mark :: f s :: right) (by
    intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha; rfl)
  have h2 : step (editMachine f) ⟨.running 3, fromRight left (.mark :: (Z ++ .mark :: f s :: right))⟩ =
      ⟨.halted .accept, leftLayout 0 used left (f s :: right)⟩ := by
    simp only [leftLayout, BinaryBlockSwap.leftTape, counter, List.replicate_zero, List.nil_append,
      List.map_replicate, bitToSymbol]
    rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, Z] at h1
  have ht := chain (chain h0 h1) (k := 1) h2
  have htime : 3 + used + 1 = used + 4 := by omega
  rwa [htime] at ht

def homeMachine : TM 2 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

theorem home_exact (remaining : Nat) (left right : List Symbol) :
    steps homeMachine ⟨.running homeMachine.start, leftLayout remaining 0 left right⟩ (remaining + 2) =
      ⟨.halted .accept, layout remaining 0 left right⟩ := by
  let W := List.replicate remaining Symbol.one
  have h0 := step_right homeMachine 0 .mark .mark (.running 1) left (W ++ .mark :: right) rfl
  have h1 := scan_right homeMachine 1 id W (.mark :: left) (.mark :: right) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h2 : step homeMachine ⟨.running 1, fromRight (W ++ .mark :: left) (.mark :: right)⟩ =
      ⟨.halted .accept, layout remaining 0 left right⟩ := by
    rw [layout_eq]
    rfl
  simp only [List.map_id, List.reverse_replicate, List.length_replicate, W] at h1
  have ht := chain (chain (j := 1) h0 h1) (k := 1) h2
  have htime : 1 + remaining + 1 = remaining + 2 := by omega
  simpa only [htime, leftLayout, BinaryBlockSwap.leftTape, counter, List.replicate_zero, List.append_nil,
    List.map_replicate, bitToSymbol, W] using ht

def forwardEditMachine (f : Symbol → Symbol) : TM 34 := seq machine (editMachine f)
def returnHomeMachine : TM 32 := seq leftMachine homeMachine
def editReturnMachine (f : Symbol → Symbol) : TM 66 := seq (forwardEditMachine f) returnHomeMachine

def editTime (index : Nat) : Nat := 2 * time index 0 + 2 * index + 6

theorem return_home (word : List Symbol) (left right : List Symbol) :
    ∃ k, k ≤ time word.length 0 + word.length + 2 ∧
      steps returnHomeMachine ⟨.running returnHomeMachine.start,
        leftLayout 0 word.length (word.reverse ++ left) right⟩ k =
        ⟨.halted .accept, layout word.length 0 left (word ++ right)⟩ := by
  obtain ⟨i, hi, ht⟩ := left_run word 0 left right
  simp only [Nat.zero_add] at ht
  obtain ⟨k, hk, hu⟩ := seq_bounded_runs leftMachine homeMachine _ _ _ i (word.length + 2)
    .accept ht (home_exact word.length left (word ++ right))
  exact ⟨k, by omega, hu⟩

/-- Reach the cell at the unary index, apply a fixed four-symbol function,
    and return to the identical control anchor with the whole counter restored.
    No symbol in the traversed data acts as a navigation delimiter. -/
theorem edit_return (f : Symbol → Symbol) (word : List Symbol) (s : Symbol) (left right : List Symbol) :
    ∃ k, k ≤ editTime word.length ∧
      steps (editReturnMachine f) ⟨.running (editReturnMachine f).start,
        layout word.length 0 left (word ++ s :: right)⟩ k =
        ⟨.halted .accept, layout word.length 0 left (word ++ f s :: right)⟩ := by
  obtain ⟨i, hi, ht⟩ := run word 0 left (s :: right)
  simp only [Nat.zero_add] at ht
  obtain ⟨j, hj, hu⟩ := seq_bounded_runs machine (editMachine f) _ _ _ i (word.length + 4)
    .accept ht (edit_exact f word.length s (word.reverse ++ left) right)
  obtain ⟨a, ha, hv⟩ := left_run word 0 left (f s :: right)
  simp only [Nat.zero_add] at hv
  obtain ⟨b, hb, hw⟩ := seq_bounded_runs leftMachine homeMachine _ _ _ a (word.length + 2)
    .accept hv (home_exact word.length left (word ++ f s :: right))
  obtain ⟨k, hk, hh⟩ := seq_bounded_runs (forwardEditMachine f) returnHomeMachine _ _ _ j b .accept hu hw
  exact ⟨k, by unfold editTime; omega, hh⟩

theorem editTime_eq (index : Nat) : editTime index = 10 * index * index + 22 * index + 12 := by
  simp only [editTime, time, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm index 5]
  omega

end PNP.TM.CountedAccess
