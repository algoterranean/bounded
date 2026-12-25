import PNP.TM.LiteralSetup
import PNP.TM.Subroutine

/-! Copy a formula's unary literal token into the exterior lookup register.
The cursor is temporarily blank during a shuttle across the formula prefix,
assignment, and length register. The original token and all other bits are
restored. Only the exterior register grows into blank space. -/
namespace PNP.TM.LiteralIndex

open PNP.Strings SegmentScan

def cursor (assignment before : BitString) (length index : Nat) (source : List Symbol) : Tape :=
  fromRight ((before.map bitToSymbol).reverse ++ .mark ::
    ((assignment.map bitToSymbol).reverse ++ .mark :: LiteralSetup.frame length index)) source

def increment : TM 12 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .one => ⟨.running 1, .blank, .left⟩
    | 1, .one | 1, .zero => ⟨.running 1, s, .left⟩
    | 1, .mark => ⟨.running 2, s, .left⟩
    | 2, .one | 2, .zero => ⟨.running 2, s, .left⟩
    | 2, .mark => ⟨.running 3, s, .left⟩
    | 3, .one => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.running 5, s, .left⟩
    | 5, .one => ⟨.running 5, s, .left⟩
    | 5, .mark => ⟨.running 6, .one, .left⟩
    | 6, .blank => ⟨.running 7, .mark, .right⟩
    | 7, .one => ⟨.running 7, s, .right⟩
    | 7, .mark => ⟨.running 8, s, .right⟩
    | 8, .mark => ⟨.running 9, s, .right⟩
    | 9, .one => ⟨.running 9, s, .right⟩
    | 9, .mark => ⟨.running 10, s, .right⟩
    | 10, .one | 10, .zero => ⟨.running 10, s, .right⟩
    | 10, .mark => ⟨.running 11, s, .right⟩
    | 11, .one | 11, .zero => ⟨.running 11, s, .right⟩
    | 11, .blank => ⟨.halted .accept, .one, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def returnData (assignment before : BitString) (length index : Nat) (later : List Symbol) : List Symbol :=
  List.replicate index .one ++ .mark :: .mark :: (List.replicate length .one ++ .mark ::
    (assignment.map bitToSymbol ++ .mark :: (before.map bitToSymbol ++ .blank :: later)))

theorem enter (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    steps increment ⟨.running increment.start, cursor assignment before length index (.one :: later)⟩
      (before.length + assignment.length + length + index + 5) =
      ⟨.running 5, fromLeft [.mark] (returnData assignment before length index later)⟩ := by
  let F := LiteralSetup.frame length index
  let A := (assignment.map bitToSymbol).reverse ++ .mark :: F
  let B := before.map bitToSymbol ++ .blank :: later
  have h0 := step_left increment 0 .one .blank (.running 1)
    ((before.map bitToSymbol).reverse ++ .mark :: A) later rfl
  have h1 := scan_left increment 1 id (before.map bitToSymbol).reverse (.mark :: A) (.blank :: later) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h1
  have h2 := step_fromLeft increment 1 .mark .mark (.running 2) A B rfl
  have h3 := scan_left increment 2 id (assignment.map bitToSymbol).reverse (.mark :: F) (.mark :: B) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h3
  have h4 := step_fromLeft increment 2 .mark .mark (.running 3) F (assignment.map bitToSymbol ++ .mark :: B) rfl
  have h5 := scan_left increment 3 id (List.replicate length .one)
    (.mark :: .mark :: (List.replicate index .one ++ [.mark])) (.mark :: (assignment.map bitToSymbol ++ .mark :: B)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h5
  have h6 : steps increment ⟨.running 3, fromLeft (.mark :: .mark :: (List.replicate index .one ++ [.mark]))
      (List.replicate length .one ++ .mark :: (assignment.map bitToSymbol ++ .mark :: B))⟩ 2 =
      ⟨.running 5, fromLeft (List.replicate index .one ++ [.mark])
        (.mark :: .mark :: (List.replicate length .one ++ .mark :: (assignment.map bitToSymbol ++ .mark :: B)))⟩ := by
    cases index <;> rfl
  have h7 := scan_left increment 5 id (List.replicate index .one) [.mark]
    (.mark :: .mark :: (List.replicate length .one ++ .mark :: (assignment.map bitToSymbol ++ .mark :: B))) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h7
  have h := chain (chain (chain (chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3)
    (j := 1) h4) h5) h6) h7
  rwa [show 1 + before.length + 1 + assignment.length + 1 + length + 2 + index =
    before.length + assignment.length + length + index + 5 by omega] at h

theorem return_run (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    steps increment ⟨.running 7, fromRight [.mark] (returnData assignment before length index later)⟩
      (index + length + assignment.length + before.length + 5) =
      ⟨.halted .accept, cursor assignment before length index (.one :: later)⟩ := by
  let B := before.map bitToSymbol ++ .blank :: later
  let A := assignment.map bitToSymbol ++ .mark :: B
  let F := List.replicate length Symbol.one ++ .mark :: A
  have h0 := scan_right increment 7 id (List.replicate index .one) [.mark] (.mark :: .mark :: F) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h0
  have h1 : steps increment ⟨.running 7, fromRight (List.replicate index .one ++ [.mark]) (.mark :: .mark :: F)⟩ 2 =
      ⟨.running 9, fromRight (.mark :: .mark :: (List.replicate index .one ++ [.mark])) F⟩ := by
    cases length <;> rfl
  have h2 := scan_right increment 9 id (List.replicate length .one)
    (.mark :: .mark :: (List.replicate index .one ++ [.mark])) (.mark :: A) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h2
  have h3 := step_right increment 9 .mark .mark (.running 10) (LiteralSetup.frame length index) A rfl
  have h4 := scan_right increment 10 id (assignment.map bitToSymbol) (.mark :: LiteralSetup.frame length index) (.mark :: B) (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.length_map, List.map_id] at h4
  have h5 := step_right increment 10 .mark .mark (.running 11)
    ((assignment.map bitToSymbol).reverse ++ .mark :: LiteralSetup.frame length index) B rfl
  have h6 := scan_right increment 11 id (before.map bitToSymbol)
    (.mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: LiteralSetup.frame length index)) (.blank :: later) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.length_map, List.map_id] at h6
  have h7 : steps increment ⟨.running 11, cursor assignment before length index (.blank :: later)⟩ 1 =
      ⟨.halted .accept, cursor assignment before length index (.one :: later)⟩ := rfl
  have h := chain (chain (chain (chain (chain (chain (chain h0 h1) h2) (j := 1) h3) h4) (j := 1) h5) h6) h7
  rwa [show index + 2 + length + 1 + assignment.length + 1 + before.length + 1 =
    index + length + assignment.length + before.length + 5 by omega] at h

theorem increment_run (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    steps increment ⟨.running increment.start, cursor assignment before length index (.one :: later)⟩
      (2 * (before.length + assignment.length + length + index) + 13) =
      ⟨.halted .accept, cursor assignment before length (index + 1) (.one :: later)⟩ := by
  have h0 := enter assignment before length index later
  have h1 : steps increment ⟨.running 5, fromLeft [.mark] (returnData assignment before length index later)⟩ 2 =
      ⟨.running 7, fromRight [.mark] (returnData assignment before length (index + 1) later)⟩ := by
    simp only [returnData, List.replicate_succ, List.cons_append]; rfl
  have h := chain (chain h0 h1) (return_run assignment before length (index + 1) later)
  rwa [show before.length + assignment.length + length + index + 5 + 2 +
    (index + 1 + length + assignment.length + before.length + 5) =
      2 * (before.length + assignment.length + length + index) + 13 by omega] at h

def embed (q : Fin 12) : Fin 14 := ⟨q.val + 1, by omega⟩
def resume : HaltState → MachineState 14
  | .accept => .running 13
  | .reject => .halted .reject

def machine : TM 14 where
  start := 0
  transition := fun q s =>
    if h : q.val = 0 then match s with
      | .one => ⟨.running (embed increment.start), s, .stay⟩
      | .zero => ⟨.halted .accept, s, .stay⟩
      | _ => ⟨.halted .reject, s, .stay⟩
    else if h' : q.val < 13 then
      let tr := increment.transition ⟨q.val - 1, by omega⟩ s
      ⟨Subroutine.mapState embed resume tr.nextState, tr.write, tr.move⟩
    else match s with
      | .one => ⟨.running 0, s, .right⟩
      | _ => ⟨.halted .reject, s, .stay⟩

theorem increment_transition (q : Fin 12) (s : Symbol) : machine.transition (embed q) s =
    ⟨Subroutine.mapState embed resume (increment.transition q s).nextState,
      (increment.transition q s).write, (increment.transition q s).move⟩ := by
  simp [machine, embed, show q.val + 1 < 13 by omega]

theorem one (assignment before : BitString) (length index : Nat) (later : List Symbol) :
    ∃ t, t ≤ 2 * (before.length + assignment.length + length + index) + 15 ∧
      steps machine ⟨.running machine.start, cursor assignment before length index (.one :: later)⟩ t =
        ⟨.running machine.start, cursor assignment (before ++ [true]) length (index + 1) later⟩ := by
  have h0 : steps machine ⟨.running machine.start, cursor assignment before length index (.one :: later)⟩ 1 =
      ⟨.running (embed increment.start), cursor assignment before length index (.one :: later)⟩ := rfl
  obtain ⟨t, ht, hr⟩ := Subroutine.bounded_run increment machine embed resume increment_transition _ _ _ .accept
    (increment_run assignment before length index later)
  have h1 := step_right machine 13 .one .one (.running machine.start)
    ((before.map bitToSymbol).reverse ++ .mark ::
      ((assignment.map bitToSymbol).reverse ++ .mark :: LiteralSetup.frame length (index + 1))) later rfl
  refine ⟨1 + t + 1, by omega, ?_⟩
  have h := chain (chain h0 hr) (j := 1) h1
  simpa only [cursor, List.map_append, List.map_cons, List.map_nil, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, bitToSymbol] using h

def time (before width length index count : Nat) : Nat :=
  count * (2 * (before + width + length + index) + 2 * count + 13) + 1

/-- Stop on the first non-one. Only zero is a valid token terminator;
the closing mark or blank rejects without accepting an unfinished index. -/
theorem run (count : Nat) (assignment before : BitString) (length index : Nat)
    (stop : Symbol) (hs : stop = .zero ∨ stop = .mark ∨ stop = .blank) (later : List Symbol) :
    ∃ t, t ≤ time before.length assignment.length length index count ∧
      steps machine ⟨.running machine.start, cursor assignment before length index
        (List.replicate count .one ++ stop :: later)⟩ t =
        ⟨.halted (if stop = .zero then .accept else .reject),
          cursor assignment (before ++ List.replicate count true) length (index + count) (stop :: later)⟩ := by
  induction count generalizing before index with
  | zero =>
      refine ⟨1, by simp [time], ?_⟩
      rcases hs with rfl | rfl | rfl <;> simp only [List.replicate_zero, List.nil_append,
        List.append_nil, Nat.add_zero] <;> rfl
  | succ count ih =>
      obtain ⟨i, hi, hr⟩ := one assignment before length index (List.replicate count .one ++ stop :: later)
      obtain ⟨j, hj, ht⟩ := ih (before ++ [true]) (index + 1)
      refine ⟨i + j, ?_, ?_⟩
      · simp only [time, List.length_append, List.length_cons, List.length_nil,
          Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at hi hj ⊢
        omega
      · have h := chain hr ht
        simpa only [List.replicate_succ, List.cons_append, List.append_assoc, List.singleton_append,
          Nat.add_assoc, Nat.add_comm 1 count] using h

end PNP.TM.LiteralIndex
