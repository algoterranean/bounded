import PNP.TM.OffsetCounter

/-! The first-occurrence counter lives beyond the formula's right mark,
leaving the literal-index allocator's left exterior free. Calls start and
finish at the assignment's left anchor. Formula cells may include the
temporary blank that pins the current token, but no interior mark. -/
namespace PNP.TM.SeenCounter

open PNP.Strings SegmentScan

inductive Action where
  | consume | restore | finish
  deriving DecidableEq

def field (used remaining : Nat) : List Symbol :=
  List.replicate used .zero ++ List.replicate remaining .one ++ [.mark]

def data (assignment : BitString) (formula : List Symbol) (used remaining : Nat) : List Symbol :=
  assignment.map bitToSymbol ++ .mark :: (formula ++ .mark :: field used remaining)

def layout (assignment : BitString) (formula : List Symbol) (used remaining : Nat) (older : List Symbol) : Tape :=
  fromRight older (.mark :: data assignment formula used remaining)

def machine (action : Action) : TM 13 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, s, .right⟩
    | 1, .zero | 1, .one => ⟨.running 1, s, .right⟩
    | 1, .mark => ⟨.running 2, s, .right⟩
    | 2, .mark => ⟨.running 3, s, .right⟩
    | 2, s => ⟨.running 2, s, .right⟩
    | 3, .zero => ⟨.running 3, s, .right⟩
    | 3, .one => if action = .consume then ⟨.running 4, .zero, .left⟩
        else ⟨.running 7, s, .left⟩
    | 3, .mark => match action with
        | .consume => ⟨.running 10, s, .left⟩
        | .restore => ⟨.running 7, s, .left⟩
        | .finish => ⟨.running 8, .one, .right⟩
    | 4, .zero => ⟨.running 4, s, .left⟩
    | 4, .mark => ⟨.running 5, s, .left⟩
    | 5, .mark => ⟨.running 6, s, .left⟩
    | 5, s => ⟨.running 5, s, .left⟩
    | 6, .zero | 6, .one => ⟨.running 6, s, .left⟩
    | 6, .mark => ⟨.halted .accept, s, .stay⟩
    | 7, .zero => ⟨.running 7, .one, .left⟩
    | 7, .mark => ⟨.running 5, s, .left⟩
    | 8, .blank => ⟨.running 9, .mark, .left⟩
    | 9, .one => ⟨.running 7, s, .left⟩
    | 10, .zero => ⟨.running 10, s, .left⟩
    | 10, .mark => ⟨.running 11, s, .left⟩
    | 11, .mark => ⟨.running 12, s, .left⟩
    | 11, s => ⟨.running 11, s, .left⟩
    | 12, .zero | 12, .one => ⟨.running 12, s, .left⟩
    | 12, .mark => ⟨.halted .reject, s, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

def back (assignment : BitString) (formula : List Symbol) (used : Nat) (older : List Symbol) : List Symbol :=
  List.replicate used .zero ++ .mark :: (formula.reverse ++ .mark ::
    ((assignment.map bitToSymbol).reverse ++ .mark :: older))

theorem enter (action : Action) (assignment : BitString) (formula : List Symbol)
    (hf : ∀ s ∈ formula, s ≠ .mark) (used remaining : Nat) (older : List Symbol) :
    steps (machine action) ⟨.running (machine action).start, layout assignment formula used remaining older⟩
      (assignment.length + formula.length + used + 3) =
      ⟨.running 3, fromRight (back assignment formula used older) (List.replicate remaining .one ++ [.mark])⟩ := by
  have h0 := step_right (machine action) 0 .mark .mark (.running 1) older (data assignment formula used remaining) rfl
  have h1 := scan_right (machine action) 1 id (assignment.map bitToSymbol) (.mark :: older)
    (.mark :: (formula ++ .mark :: field used remaining)) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_id, List.length_map] at h1
  have h2 := step_right (machine action) 1 .mark .mark (.running 2)
    ((assignment.map bitToSymbol).reverse ++ .mark :: older) (formula ++ .mark :: field used remaining) rfl
  have h3 := scan_right (machine action) 2 id formula
    (.mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)) (.mark :: field used remaining) (by
      intro s hs; have hm := hf s hs; cases s <;> simp_all [machine])
  simp only [List.map_id] at h3
  have h4 := step_right (machine action) 2 .mark .mark (.running 3)
    (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)) (field used remaining) rfl
  have h5 := scan_right (machine action) 3 id (List.replicate used .zero)
    (.mark :: (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)))
    (List.replicate remaining .one ++ [.mark]) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.length_replicate, List.reverse_replicate] at h5
  have h := chain (chain (chain (chain (chain (i := 1) h0 h1) (j := 1) h2) h3) (j := 1) h4)
    (by simpa only [field, List.append_assoc] using h5)
  rwa [show 1 + assignment.length + 1 + formula.length + 1 + used =
    assignment.length + formula.length + used + 3 by omega] at h

theorem return_run (action : Action) (restore reject : Bool) (assignment : BitString) (formula : List Symbol)
    (hf : ∀ s ∈ formula, s ≠ .mark) (used : Nat) (older rest : List Symbol) :
    steps (machine action) ⟨.running (if reject then 10 else if restore then 7 else 4),
      fromLeft (back assignment formula used older) rest⟩
      (used + formula.length + assignment.length + 3) =
      ⟨.halted (if reject then .reject else .accept), fromRight older (.mark ::
        (assignment.map bitToSymbol ++ .mark :: (formula ++ .mark ::
          (List.replicate used (if restore && !reject then .one else .zero) ++ rest))))⟩ := by
  let changed := if restore && !reject then Symbol.one else .zero
  have h0 := scan_left (machine action) (if reject then 10 else if restore then 7 else 4)
    (fun _ => changed) (List.replicate used .zero)
    (.mark :: (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older))) rest (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; cases restore <;> cases reject <;> rfl)
  simp only [List.map_replicate, List.reverse_replicate, List.length_replicate] at h0
  have h1 := step_fromLeft (machine action) (if reject then 10 else if restore then 7 else 4)
    .mark .mark (.running (if reject then 11 else 5))
    (formula.reverse ++ .mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older))
    (List.replicate used changed ++ rest) (by cases restore <;> cases reject <;> rfl)
  have h2 := scan_left (machine action) (if reject then 11 else 5) id formula.reverse
    (.mark :: ((assignment.map bitToSymbol).reverse ++ .mark :: older)) (.mark :: (List.replicate used changed ++ rest)) (by
      intro s hs; have hm := hf s (List.mem_reverse.mp hs); cases reject <;> cases s <;> simp_all [machine])
  simp only [List.length_reverse, List.map_id, List.reverse_reverse] at h2
  have h3 := step_fromLeft (machine action) (if reject then 11 else 5) .mark .mark
    (.running (if reject then 12 else 6)) ((assignment.map bitToSymbol).reverse ++ .mark :: older)
    (formula ++ .mark :: (List.replicate used changed ++ rest)) (by cases reject <;> rfl)
  have h4 := scan_left (machine action) (if reject then 12 else 6) id (assignment.map bitToSymbol).reverse
    (.mark :: older) (.mark :: (formula ++ .mark :: (List.replicate used changed ++ rest))) (by
      intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs); cases reject <;> cases b <;> rfl)
  simp only [List.length_reverse, List.length_map, List.map_id, List.reverse_reverse] at h4
  have h5 : steps (machine action) ⟨.running (if reject then 12 else 6), fromLeft (.mark :: older)
      (assignment.map bitToSymbol ++ .mark :: (formula ++ .mark :: (List.replicate used changed ++ rest)))⟩ 1 =
      ⟨.halted (if reject then .reject else .accept), fromRight older (.mark ::
        (assignment.map bitToSymbol ++ .mark :: (formula ++ .mark :: (List.replicate used changed ++ rest))))⟩ := by
    cases reject <;> rfl
  have h := chain (chain (chain (chain (chain h0 (j := 1) h1) h2) (j := 1) h3) h4) h5
  rwa [show used + 1 + formula.length + 1 + assignment.length + 1 =
    used + formula.length + assignment.length + 3 by omega] at h

theorem consume (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (used remaining : Nat) (older : List Symbol) :
    steps (machine .consume) ⟨.running (machine .consume).start, layout assignment formula used (remaining + 1) older⟩
      (2 * (assignment.length + formula.length + used) + 7) =
      ⟨.halted .accept, layout assignment formula (used + 1) remaining older⟩ := by
  have h0 := enter .consume assignment formula hf used (remaining + 1) older
  have h1 := step_left (machine .consume) 3 .one .zero (.running 4) (back assignment formula used older)
    (List.replicate remaining .one ++ [.mark]) rfl
  have h2 := return_run .consume false false assignment formula hf used older (.zero :: (List.replicate remaining .one ++ [.mark]))
  have h := chain (chain h0 (j := 1) h1) h2
  rw [show assignment.length + formula.length + used + 3 + 1 + (used + formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length + used) + 7 by omega] at h
  simpa only [layout, data, field, List.replicate_succ', List.append_assoc, List.singleton_append, ↓reduceIte] using h

theorem empty (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (used : Nat) (older : List Symbol) :
    steps (machine .consume) ⟨.running (machine .consume).start, layout assignment formula used 0 older⟩
      (2 * (assignment.length + formula.length + used) + 7) =
      ⟨.halted .reject, layout assignment formula used 0 older⟩ := by
  have h0 := enter .consume assignment formula hf used 0 older
  have h1 := step_left (machine .consume) 3 .mark .mark (.running 10) (back assignment formula used older) [] rfl
  have h2 := return_run .consume false true assignment formula hf used older [.mark]
  have h := chain (chain h0 (j := 1) h1) h2
  rw [show assignment.length + formula.length + used + 3 + 1 + (used + formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length + used) + 7 by omega] at h
  simpa only [layout, data, field, List.replicate_zero, List.nil_append, List.append_nil,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte] using h

theorem restore (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (used remaining : Nat) (older : List Symbol) :
    steps (machine .restore) ⟨.running (machine .restore).start, layout assignment formula used remaining older⟩
      (2 * (assignment.length + formula.length + used) + 7) =
      ⟨.halted .accept, layout assignment formula 0 (used + remaining) older⟩ := by
  have h0 := enter .restore assignment formula hf used remaining older
  have h1 : steps (machine .restore) ⟨.running 3, fromRight (back assignment formula used older)
      (List.replicate remaining .one ++ [.mark])⟩ 1 =
      ⟨.running 7, fromLeft (back assignment formula used older) (List.replicate remaining .one ++ [.mark])⟩ := by
    cases remaining <;> cases used <;> rfl
  have h2 := return_run .restore true false assignment formula hf used older (List.replicate remaining .one ++ [.mark])
  have h := chain (chain h0 h1) h2
  rw [show assignment.length + formula.length + used + 3 + 1 + (used + formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length + used) + 7 by omega] at h
  simpa only [layout, data, field, Bool.not_false, Bool.and_true, ↓reduceIte, List.replicate_zero,
    List.nil_append, ← List.append_assoc, List.replicate_append_replicate] using h

theorem finish_nonempty (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (used remaining : Nat) (older : List Symbol) :
    steps (machine .finish) ⟨.running (machine .finish).start, layout assignment formula used (remaining + 1) older⟩
      (2 * (assignment.length + formula.length + used) + 7) =
      ⟨.halted .accept, layout assignment formula 0 (used + remaining + 1) older⟩ := by
  have h0 := enter .finish assignment formula hf used (remaining + 1) older
  have h1 := step_left (machine .finish) 3 .one .one (.running 7) (back assignment formula used older)
    (List.replicate remaining .one ++ [.mark]) rfl
  have h2 := return_run .finish true false assignment formula hf used older (.one :: (List.replicate remaining .one ++ [.mark]))
  have h := chain (chain h0 (j := 1) h1) h2
  rw [show assignment.length + formula.length + used + 3 + 1 + (used + formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length + used) + 7 by omega] at h
  simpa only [layout, data, field, Bool.not_false, Bool.and_true, ↓reduceIte, List.replicate_zero,
    List.nil_append, ← List.cons_append, ← List.replicate_succ, ← List.append_assoc,
    List.replicate_append_replicate, Nat.add_assoc] using h

theorem finish_empty (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (used : Nat) (older : List Symbol) :
    steps (machine .finish) ⟨.running (machine .finish).start, layout assignment formula used 0 older⟩
      (2 * (assignment.length + formula.length + used) + 9) =
      ⟨.halted .accept, layout assignment formula 0 (used + 1) older⟩ := by
  have h0 := enter .finish assignment formula hf used 0 older
  have h1 : steps (machine .finish) ⟨.running 3, fromRight (back assignment formula used older) [.mark]⟩ 3 =
      ⟨.running 7, fromLeft (back assignment formula used older) [.one, .mark]⟩ := by cases used <;> rfl
  have h2 := return_run .finish true false assignment formula hf used older [.one, .mark]
  have h := chain (chain h0 h1) h2
  rw [show assignment.length + formula.length + used + 3 + 3 + (used + formula.length + assignment.length + 3) =
    2 * (assignment.length + formula.length + used) + 9 by omega] at h
  simpa only [layout, data, field, Bool.not_false, Bool.and_true, ↓reduceIte, List.replicate_zero,
    List.nil_append, List.replicate_succ', List.append_assoc, List.singleton_append] using h

theorem finish_run (assignment : BitString) (formula : List Symbol) (hf : ∀ s ∈ formula, s ≠ .mark)
    (used remaining : Nat) (older : List Symbol) :
    ∃ t, t ≤ 2 * (assignment.length + formula.length + used) + 9 ∧
      steps (machine .finish) ⟨.running (machine .finish).start, layout assignment formula used remaining older⟩ t =
        ⟨.halted .accept, layout assignment formula 0 (used + remaining + if remaining = 0 then 1 else 0) older⟩ := by
  cases remaining with
  | zero => exact ⟨_, Nat.le_refl _, finish_empty assignment formula hf used older⟩
  | succ remaining =>
      refine ⟨2 * (assignment.length + formula.length + used) + 7, by omega, ?_⟩
      simpa only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero, Nat.add_assoc] using
        finish_nonempty assignment formula hf used remaining older

end PNP.TM.SeenCounter
