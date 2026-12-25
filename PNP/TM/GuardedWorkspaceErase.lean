import PNP.Intuitionistic.InstanceRejectBoundary
import PNP.TM.DelimitedWorkspaceErase

/-! Erase through the tail parser's incidental mark runs, stopping only at
the zero-guarded outer delimiter. The complete left workspace and raw backup
are erased; the cursor and right suffix remain explicit in the contract. -/
namespace PNP.TM.GuardedWorkspaceErase

open PNP.Strings PNP.Complexity PNP.Intuitionistic.SATArithmetic SegmentScan GuardedTriple

def scanState (q : Fin 4) : Fin 6 := ⟨q.val, by omega⟩

def eraseLeft : TM 6 where
  start := 0
  transition := fun q s =>
    if h : q.val < 4 then
      match advance ⟨q.val, h⟩ s with
      | some r => ⟨.running (scanState r), .blank, .left⟩
      | none => ⟨.running 4, .blank, .left⟩
    else match q.val, s with
      | 4, .zero | 4, .one => ⟨.running 4, .blank, .left⟩
      | 4, .mark => ⟨.running 5, .blank, .left⟩
      | 5, .zero | 5, .one => ⟨.running 5, .blank, .left⟩
      | 5, .mark => ⟨.halted .accept, .blank, .stay⟩
      | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {a b c : Config 6} {i j : Nat}
    (h : steps eraseLeft a i = b) (g : steps eraseLeft b j = c) : steps eraseLeft a (i + j) = c := by
  rw [steps_add, h, g]

theorem erase_route (h : Route q word r) (left right : List Symbol) :
    steps eraseLeft ⟨.running (scanState q), fromLeft (word ++ left) right⟩ word.length =
      ⟨.running (scanState r), fromLeft left (List.replicate word.length .blank ++ right)⟩ := by
  induction h generalizing right with
  | nil => rfl
  | @step q u r s word he h ih =>
      have ht := step_fromLeft eraseLeft (scanState q) s .blank (.running (scanState u))
        (word ++ left) right (by simp [eraseLeft, scanState, q.isLt, he])
      have hu := chain (i := 1) ht (ih (.blank :: right))
      simpa only [List.length_cons, List.replicate_succ', List.append_assoc,
        List.singleton_append, Nat.add_comm 1] using hu

theorem erase_run (raw : BitString) (used remaining : Nat) (segment right : List Symbol)
    (hr : Route 0 segment 0) :
    steps eraseLeft ⟨.running eraseLeft.start,
      fromLeft (segment ++ TripleMark.delimiter ++ OuterCounter.frame used remaining (InputStateBound.sourceFrame raw)) right⟩
      (segment.length + used + remaining + raw.length + 6) =
        ⟨.halted .accept, DelimitedWorkspaceErase.output (segment.length + used + remaining + raw.length + 5) right⟩ := by
  let older := InputStateBound.sourceFrame raw
  let count := List.replicate used Symbol.zero ++ List.replicate remaining .one
  let outer := OuterCounter.frame used remaining older
  have hs := erase_route hr (TripleMark.delimiter ++ outer) right
  have hd : steps eraseLeft ⟨.running 0,
      fromLeft (TripleMark.delimiter ++ outer) (List.replicate segment.length .blank ++ right)⟩ 4 =
      ⟨.running 4, fromLeft (count ++ .mark :: older) (List.replicate (segment.length + 4) .blank ++ right)⟩ := by
    simp only [List.replicate_succ, List.cons_append]
    cases used <;> cases remaining <;> rfl
  have hc := scan_left eraseLeft 4 (fun _ => .blank) count (.mark :: older)
    (List.replicate (segment.length + 4) .blank ++ right) (by
      intro s hs
      have hm : s = .zero ∨ s = .one := by
        simp only [count, List.mem_append, List.mem_replicate] at hs
        rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hm with rfl | rfl <;> rfl)
  have hm := step_fromLeft eraseLeft 4 .mark .blank (.running 5) older
    (List.replicate (segment.length + used + remaining + 4) .blank ++ right) rfl
  have hb := scan_left eraseLeft 5 (fun _ => .blank) (raw.map bitToSymbol).reverse [.mark]
    (List.replicate (segment.length + used + remaining + 5) .blank ++ right) (by
      intro s hs
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hs)
      cases b <;> rfl)
  have he : steps eraseLeft ⟨.running 5, fromLeft [.mark]
      (List.replicate (segment.length + used + remaining + raw.length + 5) .blank ++ right)⟩ 1 =
      ⟨.halted .accept, DelimitedWorkspaceErase.output (segment.length + used + remaining + raw.length + 5) right⟩ := by rfl
  have hcount : count.length = used + remaining := by simp [count]
  simp only [List.map_const', List.reverse_replicate, hcount] at hc
  simp only [List.length_reverse, List.length_map, List.map_const', List.reverse_replicate] at hb
  have ht2 := chain (chain hs hd) hc
  have hlen : used + remaining + (segment.length + 4) = segment.length + used + remaining + 4 := by omega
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
  have htime : segment.length + 4 + (used + remaining) + 1 + raw.length + 1 =
      segment.length + used + remaining + raw.length + 6 := by omega
  simpa only [htime, older, outer, List.append_assoc, eraseLeft, scanState] using ht

def machine : TM 7 := seq DelimitedWorkspaceErase.enter eraseLeft

theorem run (raw : BitString) (total : Nat) (t : Tape)
    (h : InstanceRejectBoundary.Boundary (InputStateBound.sourceFrame raw) total t) :
    ∃ k, k ≤ tapeSpan t + 1 ∧ steps machine ⟨.running machine.start, t⟩ k =
      ⟨.halted .accept, DelimitedWorkspaceErase.output (t.left.length - 1) (t.head :: t.right)⟩ := by
  obtain ⟨used, remaining, _, segment, hr, hl⟩ := h
  have hs := erase_run raw used remaining segment (t.head :: t.right) hr
  rw [← hl] at hs
  have hlen : t.left.length = segment.length + used + remaining + raw.length + 6 := by
    rw [hl]
    simp only [List.length_append, TripleMark.delimiter, OuterCounter.frame, InputStateBound.sourceFrame,
      List.length_cons, List.length_nil, List.length_replicate, List.length_reverse, List.length_map]
    omega
  obtain ⟨k, hk, ht⟩ := seq_bounded_runs DelimitedWorkspaceErase.enter eraseLeft _ _ _ 1
    (segment.length + used + remaining + raw.length + 6) .accept (DelimitedWorkspaceErase.enter_run t) hs
  refine ⟨k, ?_, ?_⟩
  · unfold tapeSpan; omega
  · have he : t.left.length - 1 = segment.length + used + remaining + raw.length + 5 := by omega
    simpa only [machine, he] using ht

end PNP.TM.GuardedWorkspaceErase
