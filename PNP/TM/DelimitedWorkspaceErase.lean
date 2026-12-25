import PNP.Complexity.DescriptionRejectBoundary

/-! Erase the complete workspace to the left of a parser cursor, including
the protected delimiter, a partly spent outer counter, the raw backup, and
its final anchor. Interior blanks do not stop the eraser. The cursor cell
and its right suffix are retained explicitly; clearing that suffix is a
separate obligation before this component gives a fully blank tape. -/
namespace PNP.TM.DelimitedWorkspaceErase

open PNP.Strings PNP.Complexity SegmentScan TripleMark

def scanState (q : Fin 3) : Fin 5 := ⟨q.val, by omega⟩

def eraseLeft : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .blank, .left⟩
    | 1, .mark => ⟨.running 2, .blank, .left⟩
    | 2, .mark => ⟨.running 3, .blank, .left⟩
    | 0, _ | 1, _ | 2, _ => ⟨.running 0, .blank, .left⟩
    | 3, .zero | 3, .one => ⟨.running 3, .blank, .left⟩
    | 3, .mark => ⟨.running 4, .blank, .left⟩
    | 4, .zero | 4, .one => ⟨.running 4, .blank, .left⟩
    | 4, .mark => ⟨.halted .accept, .blank, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {M : TM n} {a b c : Config n} {i j : Nat}
    (h : steps M a i = b) (g : steps M b j = c) : steps M a (i + j) = c := by
  rw [steps_add, h, g]

theorem erase_route (h : Route q word r) (left right : List Symbol) :
    steps eraseLeft ⟨.running (scanState q), fromLeft (word ++ left) right⟩ word.length =
      ⟨.running (scanState r), fromLeft left (List.replicate word.length .blank ++ right)⟩ := by
  induction h generalizing right with
  | nil => rfl
  | @clean q word r s hs h ih =>
      have ht := step_fromLeft eraseLeft (scanState q) s .blank (.running (scanState 0))
        (word ++ left) right (by
          have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
          rcases hq with rfl | rfl | rfl <;> cases s <;> simp_all [eraseLeft, scanState])
      have hu := chain (i := 1) ht (ih (.blank :: right))
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
        List.singleton_append, Nat.add_comm 1] using hu
  | @mark0 word r h ih =>
      have ht := step_fromLeft eraseLeft (scanState 0) .mark .blank (.running (scanState 1))
        (word ++ left) right rfl
      have hu := chain (i := 1) ht (ih (.blank :: right))
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
        List.singleton_append, Nat.add_comm 1] using hu
  | @mark1 word r h ih =>
      have ht := step_fromLeft eraseLeft (scanState 1) .mark .blank (.running (scanState 2))
        (word ++ left) right rfl
      have hu := chain (i := 1) ht (ih (.blank :: right))
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
        List.singleton_append, Nat.add_comm 1] using hu

def output (erased : Nat) (right : List Symbol) : Tape :=
  fromRight [] (.blank :: (List.replicate erased .blank ++ right))

theorem erase_run (raw : BitString) (used remaining : Nat) (segment right : List Symbol)
    (hr : Route 0 segment 0) :
    steps eraseLeft ⟨.running eraseLeft.start,
      fromLeft (segment ++ delimiter ++ OuterCounter.frame used remaining (InputStateBound.sourceFrame raw)) right⟩
      (segment.length + used + remaining + raw.length + 6) =
        ⟨.halted .accept, output (segment.length + used + remaining + raw.length + 5) right⟩ := by
  let older := InputStateBound.sourceFrame raw
  let count := Symbol.zero :: (List.replicate used .zero ++ List.replicate remaining .one)
  let outer := OuterCounter.frame used remaining older
  have hs := erase_route hr (delimiter ++ outer) right
  have hd : steps eraseLeft ⟨.running 0,
      fromLeft (delimiter ++ outer) (List.replicate segment.length .blank ++ right)⟩ 3 =
      ⟨.running 3, fromLeft outer (List.replicate (segment.length + 3) .blank ++ right)⟩ := by
    simp only [List.replicate_succ]; rfl
  have hc := scan_left eraseLeft 3 (fun _ => .blank) count (.mark :: older)
    (List.replicate (segment.length + 3) .blank ++ right) (by
      intro s hs
      have hm : s = .zero ∨ s = .one := by
        simp only [count, List.mem_cons, List.mem_append, List.mem_replicate] at hs
        rcases hs with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hm with rfl | rfl <;> rfl)
  have hm := step_fromLeft eraseLeft 3 .mark .blank (.running 4) older
    (List.replicate (segment.length + used + remaining + 4) .blank ++ right) rfl
  have hb := scan_left eraseLeft 4 (fun _ => .blank) (raw.map bitToSymbol).reverse [.mark]
    (List.replicate (segment.length + used + remaining + 5) .blank ++ right) (by
      intro s hs
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      cases b <;> rfl)
  have he : steps eraseLeft ⟨.running 4, fromLeft [.mark]
      (List.replicate (segment.length + used + remaining + raw.length + 5) .blank ++ right)⟩ 1 =
      ⟨.halted .accept, output (segment.length + used + remaining + raw.length + 5) right⟩ := by rfl
  have houter : outer = count ++ .mark :: older := by
    simp only [outer, count, OuterCounter.frame, List.cons_append]
  have hcount : count.length = used + remaining + 1 := by simp [count]
  have hmap : (count.map (fun _ => Symbol.blank)).reverse = List.replicate count.length .blank := by
    simp only [List.map_const', List.reverse_replicate]
  rw [hmap, hcount] at hc
  simp only [List.length_reverse, List.length_map, List.map_const', List.reverse_replicate] at hb
  have ht1 := chain hs hd
  rw [houter] at ht1
  have ht2 := chain ht1 hc
  have hlen : used + remaining + 1 + (segment.length + 3) = segment.length + used + remaining + 4 := by omega
  simp only [← List.append_assoc, List.replicate_append_replicate, hlen] at ht2
  have ht3 := chain ht2 (j := 1) hm
  have hmrep : Symbol.blank :: (List.replicate (segment.length + used + remaining + 4) .blank ++ right) =
      List.replicate (segment.length + used + remaining + 5) .blank ++ right := by
    simp only [List.replicate_succ, List.cons_append]
  rw [hmrep] at ht3
  have ht4 := chain ht3 hb
  have hraw : raw.length + (segment.length + used + remaining + 5) =
      segment.length + used + remaining + raw.length + 5 := by omega
  simp only [← List.append_assoc, List.replicate_append_replicate, hraw] at ht4
  have ht := chain ht4 he
  have htime : segment.length + 3 + (used + remaining + 1) + 1 + raw.length + 1 =
      segment.length + used + remaining + raw.length + 6 := by omega
  simpa only [htime, older, outer, count, OuterCounter.frame, List.append_assoc,
    List.cons_append, eraseLeft, scanState] using ht

def enter : TM 1 where
  start := 0
  transition := fun _ s => ⟨.halted .accept, s, .left⟩

def machine : TM 6 := seq enter eraseLeft

theorem enter_run (t : Tape) :
    steps enter ⟨.running enter.start, t⟩ 1 = ⟨.halted .accept, fromLeft t.left (t.head :: t.right)⟩ := by
  cases t with
  | mk left head right => cases left <;> rfl

/-- The original cursor and right suffix remain in the output, beyond the
erased prefix. The runtime is linear in the original tape's represented span. -/
theorem run (raw : BitString) (total : Nat) (t : Tape)
    (h : DescriptionRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t) :
    ∃ k, k ≤ tapeSpan t + 1 ∧ steps machine ⟨.running machine.start, t⟩ k =
      ⟨.halted .accept, output (t.left.length - 1) (t.head :: t.right)⟩ := by
  obtain ⟨used, remaining, _, segment, hr, hl⟩ := h
  have hs := erase_run raw used remaining segment (t.head :: t.right) hr
  rw [← hl] at hs
  have hlen : t.left.length = segment.length + used + remaining + raw.length + 6 := by
    rw [hl]
    simp only [List.length_append, delimiter, OuterCounter.frame, InputStateBound.sourceFrame,
      List.length_cons, List.length_nil, List.length_replicate, List.length_reverse, List.length_map]
    omega
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs enter eraseLeft _ _ _ 1
    (segment.length + used + remaining + raw.length + 6) .accept (enter_run t) hs
  refine ⟨k, ?_, ?_⟩
  · unfold tapeSpan; omega
  · have he : t.left.length - 1 = segment.length + used + remaining + raw.length + 5 := by omega
    simpa only [machine, he] using ht

theorem description_run (raw rest : BitString) (n : Nat)
    (hp : PrefixCode.parseNat raw = some (n, rest)) :
    let t := MachineDescriptionCheck.resultTape raw (InputStateBound.sourceFrame raw)
    ∃ k, k ≤ tapeSpan t + 1 ∧ steps machine ⟨.running machine.start, t⟩ k =
      ⟨.halted .accept, output (t.left.length - 1) (t.head :: t.right)⟩ :=
  run raw n _ (DescriptionRejectBoundary.description_result raw rest n _ hp)

def polynomial : Polynomial := Polynomial.add MachineDescriptionCheck.timePolynomial [2, 1]

theorem polynomial_eval (size : Nat) :
    polynomial.eval size = MachineDescriptionCheck.timePolynomial.eval size + size + 2 := by
  simp only [polynomial, Polynomial.eval_add, Polynomial.eval, Nat.mul_zero, Nat.add_zero,
    Nat.mul_one]
  omega

theorem description_polynomial_run (raw rest : BitString) (n : Nat)
    (hp : PrefixCode.parseNat raw = some (n, rest)) :
    let t := MachineDescriptionCheck.resultTape raw (InputStateBound.sourceFrame raw)
    ∃ k, k ≤ polynomial.eval raw.length ∧ steps machine ⟨.running machine.start, t⟩ k =
      ⟨.halted .accept, output (t.left.length - 1) (t.head :: t.right)⟩ := by
  obtain ⟨k, hk, ht⟩ := description_run raw rest n hp
  have hs := DescriptionRejectBoundary.result_span raw
  exact ⟨k, by rw [polynomial_eval]; omega, ht⟩

end PNP.TM.DelimitedWorkspaceErase
