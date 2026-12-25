import PNP.TM.PositionRegister

/-! Consume an exterior unary request counter across a bounded position
register. Exhaustion restores the request counter. The position register,
its capacity, all data, and exterior frames are preserved. -/
namespace PNP.TM.OffsetCounter

open SegmentScan

def requests (used remaining : Nat) (older : List Symbol) : List Symbol :=
  List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older

def layout (used remaining spare index : Nat) (older data : List Symbol) : Tape :=
  PositionRegister.layout spare index (requests used remaining older) data

theorem layout_eq (used remaining spare index : Nat) (older data : List Symbol) :
    layout used remaining spare index older data = fromRight
      (List.replicate index .one ++ .mark :: (List.replicate spare .zero ++ .mark ::
        (List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older))) (.mark :: data) := by
  simp only [layout, PositionRegister.layout_eq, requests]

def machine : TM 10 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .one => ⟨.running 1, .one, .left⟩
    | 1, .mark => ⟨.running 2, .mark, .left⟩
    | 2, .zero => ⟨.running 2, .zero, .left⟩
    | 2, .mark => ⟨.running 3, .mark, .left⟩
    | 3, .zero => ⟨.running 3, .zero, .left⟩
    | 3, .one => ⟨.running 4, .zero, .right⟩
    | 3, .mark => ⟨.running 7, .mark, .right⟩
    | 4, .zero => ⟨.running 4, .zero, .right⟩
    | 4, .mark => ⟨.running 5, .mark, .right⟩
    | 5, .zero => ⟨.running 5, .zero, .right⟩
    | 5, .mark => ⟨.running 6, .mark, .right⟩
    | 6, .one => ⟨.running 6, .one, .right⟩
    | 6, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 7, .zero => ⟨.running 7, .one, .right⟩
    | 7, .mark => ⟨.running 8, .mark, .right⟩
    | 8, .zero => ⟨.running 8, .zero, .right⟩
    | 8, .mark => ⟨.running 9, .mark, .right⟩
    | 9, .one => ⟨.running 9, .one, .right⟩
    | 9, .mark => ⟨.halted .reject, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

private theorem leftScan (q : Fin 10) (s : Symbol) (n : Nat) (older data : List Symbol)
    (h : machine.transition q s = ⟨.running q, s, .left⟩) :
    steps machine ⟨.running q, fromLeft (List.replicate n s ++ older) data⟩ n =
      ⟨.running q, fromLeft older (List.replicate n s ++ data)⟩ := by
  simpa using scan_left machine q id (List.replicate n s) older data
    (by intro v hv; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hv; exact h)

private theorem rightScan (q : Fin 10) (s w : Symbol) (n : Nat) (older data : List Symbol)
    (h : machine.transition q s = ⟨.running q, w, .right⟩) :
    steps machine ⟨.running q, fromRight older (List.replicate n s ++ data)⟩ n =
      ⟨.running q, fromRight (List.replicate n w ++ older) data⟩ := by
  simpa using scan_right machine q (fun _ => w) (List.replicate n s) older data
    (by intro v hv; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hv; exact h)

def returnData (used spare index : Nat) (data : List Symbol) : List Symbol :=
  List.replicate used .zero ++ .mark :: (List.replicate spare .zero ++ .mark ::
    (List.replicate index .one ++ .mark :: data))

theorem enter (used remaining spare index : Nat) (older data : List Symbol) :
    steps machine ⟨.running machine.start, layout used remaining spare index older data⟩
      (index + spare + used + 3) =
      ⟨.running 3, fromLeft (List.replicate remaining .one ++ .mark :: older)
        (returnData used spare index data)⟩ := by
  let R := List.replicate used Symbol.zero ++ (List.replicate remaining .one ++ .mark :: older)
  let S := List.replicate spare Symbol.zero ++ .mark :: R
  have h0 := step_left machine 0 .mark .mark (.running 1) (List.replicate index .one ++ .mark :: S) data rfl
  have h1 := leftScan 1 .one index (.mark :: S) (.mark :: data) rfl
  have h2 := step_fromLeft machine 1 .mark .mark (.running 2) S (List.replicate index .one ++ .mark :: data) rfl
  have h3 := leftScan 2 .zero spare (.mark :: R) (.mark :: (List.replicate index .one ++ .mark :: data)) rfl
  have h4 := step_fromLeft machine 2 .mark .mark (.running 3) R
    (List.replicate spare .zero ++ .mark :: (List.replicate index .one ++ .mark :: data)) rfl
  have h5 := leftScan 3 .zero used (List.replicate remaining .one ++ .mark :: older)
    (.mark :: (List.replicate spare .zero ++ .mark :: (List.replicate index .one ++ .mark :: data))) rfl
  have h := chain (chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) (j := 1) h4) h5
  rw [show 1 + index + 1 + spare + 1 + used = index + spare + used + 3 by omega] at h
  simpa only [layout_eq, R, S, returnData, List.append_assoc] using h

private theorem returnRun (restore : Bool) (used spare index : Nat) (older data : List Symbol) :
    steps machine ⟨.running (if restore then 7 else 4), fromRight older (returnData used spare index data)⟩
      (used + spare + index + 3) =
      ⟨.halted (if restore then .reject else .accept), fromRight
        (List.replicate index .one ++ .mark :: (List.replicate spare .zero ++ .mark ::
          (List.replicate used (if restore then .one else .zero) ++ older))) (.mark :: data)⟩ := by
  let W := List.replicate index Symbol.one ++ .mark :: data
  let S := List.replicate spare Symbol.zero ++ .mark :: W
  let changed := if restore then Symbol.one else .zero
  have h0 := rightScan (if restore then 7 else 4) .zero changed used older (.mark :: S)
    (by cases restore <;> rfl)
  have h1 := step_right machine (if restore then 7 else 4) .mark .mark
    (.running (if restore then 8 else 5)) (List.replicate used changed ++ older) S (by cases restore <;> rfl)
  have h2 := rightScan (if restore then 8 else 5) .zero .zero spare
    (.mark :: (List.replicate used changed ++ older)) (.mark :: W) (by cases restore <;> rfl)
  have h3 := step_right machine (if restore then 8 else 5) .mark .mark
    (.running (if restore then 9 else 6))
    (List.replicate spare .zero ++ .mark :: (List.replicate used changed ++ older)) W (by cases restore <;> rfl)
  have h4 := rightScan (if restore then 9 else 6) .one .one index
    (.mark :: (List.replicate spare .zero ++ .mark :: (List.replicate used changed ++ older)))
    (.mark :: data) (by cases restore <;> rfl)
  have h5 : steps machine ⟨.running (if restore then 9 else 6), fromRight
      (List.replicate index .one ++ .mark :: (List.replicate spare .zero ++ .mark ::
        (List.replicate used changed ++ older))) (.mark :: data)⟩ 1 =
      ⟨.halted (if restore then .reject else .accept), fromRight
        (List.replicate index .one ++ .mark :: (List.replicate spare .zero ++ .mark ::
          (List.replicate used changed ++ older))) (.mark :: data)⟩ := by cases restore <;> rfl
  have h := chain (chain (chain (chain (chain h0 (j := 1) h1) h2) (j := 1) h3) h4) h5
  rwa [show used + 1 + spare + 1 + index + 1 = used + spare + index + 3 by omega] at h

theorem consume (used remaining spare index : Nat) (older data : List Symbol) :
    steps machine ⟨.running machine.start, layout used (remaining + 1) spare index older data⟩
      (2 * (index + spare + used) + 7) =
      ⟨.halted .accept, layout (used + 1) remaining spare index older data⟩ := by
  have h0 := enter used (remaining + 1) spare index older data
  have h1 := step_right machine 3 .one .zero (.running 4)
    (List.replicate remaining .one ++ .mark :: older) (returnData used spare index data) rfl
  have h2 := returnRun false used spare index (.zero :: (List.replicate remaining .one ++ .mark :: older)) data
  have h := chain (chain h0 (j := 1) h1) h2
  rw [show index + spare + used + 3 + 1 + (used + spare + index + 3) =
    2 * (index + spare + used) + 7 by omega] at h
  simpa only [Bool.false_eq_true, ↓reduceIte, layout_eq, List.replicate_succ',
    List.append_assoc, List.singleton_append] using h

theorem exhausted (used spare index : Nat) (older data : List Symbol) :
    steps machine ⟨.running machine.start, layout used 0 spare index older data⟩
      (2 * (index + spare + used) + 7) =
      ⟨.halted .reject, layout 0 used spare index older data⟩ := by
  have h0 := enter used 0 spare index older data
  have h1 := step_right machine 3 .mark .mark (.running 7) older (returnData used spare index data) rfl
  have h2 := returnRun true used spare index (.mark :: older) data
  have h := chain (chain h0 (j := 1) h1) h2
  rw [show index + spare + used + 3 + 1 + (used + spare + index + 3) =
    2 * (index + spare + used) + 7 by omega] at h
  simpa only [↓reduceIte, layout_eq, List.replicate_zero, List.nil_append] using h

end PNP.TM.OffsetCounter
