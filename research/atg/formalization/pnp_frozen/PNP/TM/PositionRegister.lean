import PNP.TM.IndexedCell

/-!
# A bounded-capacity unary head-position register

The spare zeros lie outside the active counter's left delimiter. Moving that
delimiter changes the index without moving the right anchor or any data cell.
The seven-state machine implements a fixed left/right/stay update, returns
to the same anchor, and rejects overflow or underflow without changing tape.
The layout is prepared; allocating its capacity from raw input is separate.
-/

namespace PNP.TM.PositionRegister

open SegmentScan

def frame (spare : Nat) (older : List Symbol) : List Symbol :=
  List.replicate spare .zero ++ .mark :: older

def layout (spare index : Nat) (older data : List Symbol) : Tape :=
  CountedAccess.layout index 0 (frame spare older) data

theorem layout_eq (spare index : Nat) (older data : List Symbol) :
    layout spare index older data = fromRight
      (List.replicate index .one ++ .mark :: (List.replicate spare .zero ++ .mark :: older))
      (.mark :: data) := by
  simp only [layout, CountedAccess.layout_eq, List.replicate_zero, List.nil_append, frame]

def machine (d : Direction) : TM 7 where
  start := 0
  transition := fun q s => match d with
    | .right => match q.val, s with
      | 0, .mark => ⟨.running 1, .mark, .left⟩
      | 1, .one => ⟨.running 1, .one, .left⟩
      | 1, .mark => ⟨.running 2, .mark, .left⟩
      | 2, .zero => ⟨.running 3, .mark, .right⟩
      | 3, .mark => ⟨.running 4, .one, .right⟩
      | 4, .one => ⟨.running 4, .one, .right⟩
      | 4, .mark => ⟨.halted .accept, .mark, .stay⟩
      | 2, .mark => ⟨.running 5, .mark, .right⟩
      | 5, .mark => ⟨.running 6, .mark, .right⟩
      | 6, .one => ⟨.running 6, .one, .right⟩
      | 6, .mark => ⟨.halted .reject, .mark, .stay⟩
      | _, s => ⟨.halted .reject, s, .stay⟩
    | .left => match q.val, s with
      | 0, .mark => ⟨.running 1, .mark, .left⟩
      | 1, .one => ⟨.running 1, .one, .left⟩
      | 1, .mark => ⟨.running 2, .mark, .right⟩
      | 2, .one => ⟨.running 3, .mark, .left⟩
      | 3, .mark => ⟨.running 4, .zero, .right⟩
      | 4, .mark => ⟨.running 5, .mark, .right⟩
      | 5, .one => ⟨.running 5, .one, .right⟩
      | 5, .mark => ⟨.halted .accept, .mark, .stay⟩
      | _, s => ⟨.halted .reject, s, .stay⟩
    | .stay => if s = .mark then ⟨.halted .accept, .mark, .stay⟩
      else ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem scan_ones_left (d : Direction) (index : Nat) (older data : List Symbol)
    (hd : d = .left ∨ d = .right) :
    steps (machine d) ⟨.running 0, fromRight (List.replicate index .one ++ .mark :: older) (.mark :: data)⟩
      (index + 1) =
      ⟨.running 1, fromRight older (.mark :: (List.replicate index .one ++ .mark :: data))⟩ := by
  have h0 := step_left (machine d) 0 .mark .mark (.running 1)
    (List.replicate index .one ++ .mark :: older) data (by rcases hd with rfl | rfl <;> rfl)
  have h1 := scan_left (machine d) 1 id (List.replicate index .one) (.mark :: older) (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs
    rcases hd with rfl | rfl <;> rfl)
  simpa only [List.length_replicate, List.map_id, List.reverse_replicate, Nat.add_comm 1 index] using
    chain (j := 1) h0 h1

theorem right_exact (spare index : Nat) (older data : List Symbol) :
    steps (machine .right) ⟨.running 0, layout (spare + 1) index older data⟩ (2 * index + 5) =
      ⟨.halted .accept, layout spare (index + 1) older data⟩ := by
  let Z := List.replicate spare Symbol.zero ++ .mark :: older
  let W := List.replicate index Symbol.one
  have h0 := scan_ones_left .right index (.zero :: Z) data (Or.inr rfl)
  have h1 : steps (machine .right)
      ⟨.running 1, fromRight (.zero :: Z) (.mark :: (W ++ .mark :: data))⟩ 3 =
      ⟨.running 4, fromRight (.one :: .mark :: Z) (W ++ .mark :: data)⟩ := by
    cases index <;> rfl
  have h2 := scan_right (machine .right) 4 id W (.one :: .mark :: Z) (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h3 : step (machine .right)
      ⟨.running 4, fromRight (W ++ .one :: .mark :: Z) (.mark :: data)⟩ =
      ⟨.halted .accept, fromRight (W ++ .one :: .mark :: Z) (.mark :: data)⟩ := rfl
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, W] at h2
  have ht := chain (chain (chain h0 h1) h2) (k := 1) h3
  have htime : index + 1 + 3 + index + 1 = 2 * index + 5 := by omega
  have he : W ++ .one :: .mark :: Z = List.replicate (index + 1) .one ++ .mark :: Z := by
    simp only [W, List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [he] at ht
  simpa only [htime, layout_eq, List.replicate_succ, List.cons_append, Z, W] using ht

theorem right_full (index : Nat) (older data : List Symbol) :
    steps (machine .right) ⟨.running 0, layout 0 index older data⟩ (2 * index + 5) =
      ⟨.halted .reject, layout 0 index older data⟩ := by
  let W := List.replicate index Symbol.one
  have h0 := scan_ones_left .right index (.mark :: older) data (Or.inr rfl)
  have h1 : steps (machine .right)
      ⟨.running 1, fromRight (.mark :: older) (.mark :: (W ++ .mark :: data))⟩ 3 =
      ⟨.running 6, fromRight (.mark :: .mark :: older) (W ++ .mark :: data)⟩ := by
    cases index <;> rfl
  have h2 := scan_right (machine .right) 6 id W (.mark :: .mark :: older) (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h3 : step (machine .right)
      ⟨.running 6, fromRight (W ++ .mark :: .mark :: older) (.mark :: data)⟩ =
      ⟨.halted .reject, layout 0 index older data⟩ := by rw [layout_eq]; rfl
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, W] at h2
  have ht := chain (chain (chain h0 h1) h2) (k := 1) h3
  have htime : index + 1 + 3 + index + 1 = 2 * index + 5 := by omega
  simpa only [htime, layout_eq, List.replicate_zero, List.nil_append, W] using ht

theorem left_exact (spare index : Nat) (older data : List Symbol) :
    steps (machine .left) ⟨.running 0, layout spare (index + 1) older data⟩ (2 * index + 7) =
      ⟨.halted .accept, layout (spare + 1) index older data⟩ := by
  let Z := List.replicate spare Symbol.zero ++ .mark :: older
  let W := List.replicate index Symbol.one
  have h0 := scan_ones_left .left (index + 1) Z data (Or.inl rfl)
  have h1 : steps (machine .left)
      ⟨.running 1, fromRight Z (.mark :: (.one :: (W ++ .mark :: data)))⟩ 4 =
      ⟨.running 5, fromRight (.mark :: .zero :: Z) (W ++ .mark :: data)⟩ := by
    cases index <;> rfl
  have h2 := scan_right (machine .left) 5 id W (.mark :: .zero :: Z) (.mark :: data) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have h3 : step (machine .left)
      ⟨.running 5, fromRight (W ++ .mark :: .zero :: Z) (.mark :: data)⟩ =
      ⟨.halted .accept, layout (spare + 1) index older data⟩ := by
    rw [layout_eq]; simp only [List.replicate_succ, List.cons_append]; rfl
  simp only [List.replicate_succ, List.cons_append] at h0
  simp only [List.length_replicate, List.map_id, List.reverse_replicate, W] at h2
  have ht := chain (chain (chain h0 h1) h2) (k := 1) h3
  have htime : index + 1 + 1 + 4 + index + 1 = 2 * index + 7 := by omega
  simpa only [htime, layout_eq, List.replicate_succ, List.cons_append, Z, W] using ht

theorem left_empty (spare : Nat) (older data : List Symbol) :
    steps (machine .left) ⟨.running 0, layout spare 0 older data⟩ 3 =
      ⟨.halted .reject, layout spare 0 older data⟩ := rfl

theorem stay_exact (spare index : Nat) (older data : List Symbol) :
    steps (machine .stay) ⟨.running 0, layout spare index older data⟩ 1 =
      ⟨.halted .accept, layout spare index older data⟩ := rfl

def update : Direction → Nat → Nat → Option (Nat × Nat)
  | .right, 0, _ => none
  | .right, spare + 1, index => some (spare, index + 1)
  | .left, _, 0 => none
  | .left, spare, index + 1 => some (spare + 1, index)
  | .stay, spare, index => some (spare, index)

def outcome (d : Direction) (spare index : Nat) : HaltState :=
  if (update d spare index).isSome then .accept else .reject

def resultTape (d : Direction) (spare index : Nat) (older data : List Symbol) : Tape :=
  match update d spare index with
  | none => layout spare index older data
  | some (s, i) => layout s i older data

theorem run (d : Direction) (spare index : Nat) (older data : List Symbol) :
    ∃ k, k ≤ 2 * index + 5 ∧
      steps (machine d) ⟨.running (machine d).start, layout spare index older data⟩ k =
        ⟨.halted (outcome d spare index), resultTape d spare index older data⟩ := by
  cases d with
  | right => cases spare with
    | zero => exact ⟨_, Nat.le_refl _, right_full index older data⟩
    | succ spare => exact ⟨_, Nat.le_refl _, right_exact spare index older data⟩
  | left => cases index with
    | zero => exact ⟨3, by omega, left_empty spare older data⟩
    | succ index => exact ⟨_, by omega, left_exact spare index older data⟩
  | stay => exact ⟨1, by omega, stay_exact spare index older data⟩

theorem update_capacity {d : Direction} {spare index s i : Nat}
    (h : update d spare index = some (s, i)) : s + i = spare + index := by
  cases d <;> cases spare <;> cases index <;> simp [update] at h <;> obtain ⟨rfl, rfl⟩ := h <;> omega

theorem update_exists (d : Direction) {spare index : Nat} (hs : 0 < spare) (hi : 0 < index) :
    ∃ s i, update d spare index = some (s, i) := by
  cases d <;> cases spare <;> cases index <;> simp_all [update]

theorem layout_span (spare index : Nat) (older data : List Symbol) :
    tapeSpan (layout spare index older data) = spare + index + older.length + data.length + 3 := by
  simp [layout_eq, tapeSpan, fromRight]
  omega

theorem result_span (d : Direction) (spare index : Nat) (older data : List Symbol) :
    tapeSpan (resultTape d spare index older data) = tapeSpan (layout spare index older data) := by
  cases h : update d spare index with
  | none => simp [resultTape, h]
  | some p =>
    obtain ⟨s, i⟩ := p
    have hc := update_capacity h
    simp [resultTape, h, layout_span]
    omega

end PNP.TM.PositionRegister
