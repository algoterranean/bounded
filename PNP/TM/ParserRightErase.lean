import PNP.TM.SegmentScan
import PNP.TM.Transducer

/-! Clear a parser's cursor and unread suffix. At a blank cursor the machine
inspects the zero run on the left: a positive spent counter ending at a mark
means an internal gap; any other admitted shape means the actual input end.
The original left zipper is restored exactly before erasing the right suffix.
Only seven fixed states are used; no workspace length is supplied in control. -/
namespace PNP.TM.ParserRightErase

open PNP.Strings SegmentScan

inductive Shape : Tape → Prop
  | bits (left : List Symbol) (b : Bool) (rest : BitString) :
      Shape (fromRight left ((b :: rest).map bitToSymbol ++ [.blank]))
  | ending (count : Nat) (s : Symbol) (left : List Symbol)
      (hs : s ≠ .zero) (hm : count = 0 ∨ s ≠ .mark) :
      Shape (fromRight (List.replicate count .zero ++ s :: left) [.blank])
  | exhausted (used gap : Nat) (input : BitString) (left : List Symbol) (hu : 0 < used) :
      Shape (fromRight (List.replicate used .zero ++ .mark :: left)
        (List.replicate gap .blank ++ .mark :: (input.map bitToSymbol ++ [.blank])))

def machine : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .zero | 0, .one | 0, .mark => ⟨.running 1, .blank, .right⟩
    | 0, .blank => ⟨.running 2, .mark, .left⟩
    | 1, .zero | 1, .one => ⟨.running 1, .blank, .right⟩
    | 1, .blank => ⟨.halted .accept, .blank, .stay⟩
    | 2, .zero => ⟨.running 3, s, .left⟩
    | 2, _ => ⟨.running 4, s, .right⟩
    | 3, .zero => ⟨.running 3, s, .left⟩
    | 3, .mark => ⟨.running 5, s, .right⟩
    | 3, .one | 3, .blank => ⟨.running 4, s, .right⟩
    | 4, .zero => ⟨.running 4, s, .right⟩
    | 4, .mark => ⟨.halted .accept, .blank, .stay⟩
    | 5, .zero => ⟨.running 5, s, .right⟩
    | 5, .mark => ⟨.running 6, .blank, .right⟩
    | 6, .blank => ⟨.running 6, s, .right⟩
    | 6, .mark => ⟨.running 1, .blank, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

def output (t : Tape) : Tape :=
  fromRight (List.replicate t.right.length .blank ++ t.left) [.blank]

private theorem chain {a b c : Config 7} {i j : Nat}
    (h : steps machine a i = b) (g : steps machine b j = c) : steps machine a (i + j) = c := by
  rw [steps_add, h, g]

theorem binary_run (input : BitString) (left : List Symbol) :
    steps machine ⟨.running 1, fromRight left (input.map bitToSymbol ++ [.blank])⟩
      (input.length + 1) =
      ⟨.halted .accept, fromRight (List.replicate input.length .blank ++ left) [.blank]⟩ := by
  have hs := scan_right machine 1 (fun _ => .blank) (input.map bitToSymbol) left [.blank] (by
    intro s hs; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hs; cases b <;> rfl)
  simp only [List.map_const', List.length_map, List.reverse_replicate] at hs
  exact chain hs (j := 1) rfl

theorem bits_run (left : List Symbol) (b : Bool) (rest : BitString) :
    steps machine ⟨.running machine.start, fromRight left ((b :: rest).map bitToSymbol ++ [.blank])⟩
      (rest.length + 2) =
      ⟨.halted .accept, fromRight (List.replicate (rest.length + 1) .blank ++ left) [.blank]⟩ := by
  have ht := step_right machine 0 (bitToSymbol b) .blank (.running 1) left
    (rest.map bitToSymbol ++ [.blank]) (by cases b <;> rfl)
  have hu := chain (i := 1) ht (binary_run rest (.blank :: left))
  simpa only [List.replicate_succ', List.append_assoc, List.singleton_append,
    Nat.add_comm 1, Nat.add_assoc] using hu

theorem ending_run (count : Nat) (s : Symbol) (left : List Symbol)
    (hs : s ≠ .zero) (hm : count = 0 ∨ s ≠ .mark) :
    steps machine ⟨.running machine.start,
      fromRight (List.replicate count .zero ++ s :: left) [.blank]⟩ (2 * count + 3) =
      ⟨.halted .accept, fromRight (List.replicate count .zero ++ s :: left) [.blank]⟩ := by
  cases count with
  | zero => cases s <;> simp_all [List.replicate_zero, List.nil_append] <;> rfl
  | succ count =>
      have hmark : s ≠ .mark := hm.resolve_left (by omega)
      have h0 := step_left machine 0 .blank .mark (.running 2)
        (List.replicate (count + 1) .zero ++ s :: left) [] rfl
      have h1 := step_fromLeft machine 2 .zero .zero (.running 3)
        (List.replicate count .zero ++ s :: left) [.mark] rfl
      have h2 := scan_left machine 3 id (List.replicate count .zero) (s :: left) [.zero, .mark] (by
        intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha; rfl)
      simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h2
      have h3 := step_right machine 3 s s (.running 4) left
        (List.replicate (count + 1) .zero ++ [.mark]) (by cases s <;> simp_all [machine])
      have h4 := scan_right machine 4 id (List.replicate (count + 1) .zero) (s :: left) [.mark] (by
        intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha; rfl)
      simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h4
      have h5 : steps machine ⟨.running 4,
          fromRight (List.replicate (count + 1) .zero ++ s :: left) [.mark]⟩ 1 =
          ⟨.halted .accept, fromRight (List.replicate (count + 1) .zero ++ s :: left) [.blank]⟩ := by rfl
      have hfirst := chain (i := 1) h0 (j := 1) (by
        simpa only [List.replicate_succ, List.cons_append] using h1)
      have hsecond := chain hfirst h2
      have heq : List.replicate count Symbol.zero ++ [.zero, .mark] =
          List.replicate (count + 1) .zero ++ [.mark] := by
        simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [heq] at hsecond
      have ht := chain (chain (chain hsecond (j := 1) h3) h4) h5
      have htime : 1 + 1 + count + 1 + (count + 1) + 1 = 2 * (count + 1) + 3 := by omega
      simpa only [htime] using ht

theorem gap_run (gap : Nat) (input : BitString) (left : List Symbol) :
    steps machine ⟨.running 6, fromRight left
      (List.replicate gap .blank ++ .mark :: (input.map bitToSymbol ++ [.blank]))⟩
      (gap + input.length + 2) =
      ⟨.halted .accept, fromRight (List.replicate (gap + input.length + 1) .blank ++ left) [.blank]⟩ := by
  have h0 := scan_right machine 6 id (List.replicate gap .blank) left
    (.mark :: (input.map bitToSymbol ++ [.blank])) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h0
  have h1 := step_right machine 6 .mark .blank (.running 1) (List.replicate gap .blank ++ left)
    (input.map bitToSymbol ++ [.blank]) rfl
  have h2 := binary_run input (.blank :: (List.replicate gap .blank ++ left))
  have ht := chain (chain h0 (j := 1) h1) h2
  have hr : List.replicate input.length Symbol.blank ++ .blank :: (List.replicate gap .blank ++ left) =
      List.replicate (gap + input.length + 1) .blank ++ left := by
    rw [← List.cons_append, ← List.replicate_succ, ← List.append_assoc, List.replicate_append_replicate]
    congr 2; omega
  rw [hr] at ht
  have htime : gap + 1 + (input.length + 1) = gap + input.length + 2 := by omega
  simpa only [htime] using ht

theorem exhausted_run (used gap : Nat) (input : BitString) (left : List Symbol) (hu : 0 < used) :
    ∃ k, k ≤ 2 * used + gap + input.length + 4 ∧
      steps machine ⟨.running machine.start,
        fromRight (List.replicate used .zero ++ .mark :: left)
          (List.replicate gap .blank ++ .mark :: (input.map bitToSymbol ++ [.blank]))⟩ k =
        ⟨.halted .accept, fromRight
          (List.replicate (gap + input.length + 1) .blank ++ (List.replicate used .zero ++ .mark :: left)) [.blank]⟩ := by
  cases gap with
  | zero =>
      have h0 := step_right machine 0 .mark .blank (.running 1)
        (List.replicate used .zero ++ .mark :: left) (input.map bitToSymbol ++ [.blank]) rfl
      have ht := chain (i := 1) h0 (binary_run input (.blank :: (List.replicate used .zero ++ .mark :: left)))
      refine ⟨input.length + 2, by omega, ?_⟩
      simpa only [List.replicate_zero, List.nil_append, List.replicate_succ',
        List.append_assoc, List.singleton_append, Nat.zero_add, Nat.add_comm 1, Nat.add_assoc] using ht
  | succ gap =>
      obtain ⟨used, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : used ≠ 0)
      let tail := List.replicate gap Symbol.blank ++ .mark :: (input.map bitToSymbol ++ [.blank])
      let older := List.replicate (used + 1) Symbol.zero ++ .mark :: left
      have h0 := step_left machine 0 .blank .mark (.running 2) older tail rfl
      have h1 := step_fromLeft machine 2 .zero .zero (.running 3)
        (List.replicate used .zero ++ .mark :: left) (.mark :: tail) rfl
      have h2 := scan_left machine 3 id (List.replicate used .zero) (.mark :: left) (.zero :: .mark :: tail) (by
        intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
      simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h2
      have h3 := step_right machine 3 .mark .mark (.running 5) left
        (List.replicate (used + 1) .zero ++ .mark :: tail) rfl
      have h4 := scan_right machine 5 id (List.replicate (used + 1) .zero) (.mark :: left) (.mark :: tail) (by
        intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
      simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h4
      have h5 := step_right machine 5 .mark .blank (.running 6) older tail rfl
      have h6 := gap_run gap input (.blank :: older)
      have ht1 := chain (i := 1) h0 (j := 1) (by
        simpa only [older, List.replicate_succ, List.cons_append] using h1)
      have ht2 := chain ht1 h2
      have heq : List.replicate used Symbol.zero ++ .zero :: .mark :: tail =
          List.replicate (used + 1) .zero ++ .mark :: tail := by
        simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [heq] at ht2
      have ht := chain (chain (chain (chain ht2 (j := 1) h3) h4) (j := 1) h5) h6
      refine ⟨2 + used + 1 + (used + 1) + 1 + (gap + input.length + 2), by omega, ?_⟩
      have hr : List.replicate (gap + input.length + 1) Symbol.blank ++ .blank :: older =
          List.replicate (gap + 1 + input.length + 1) .blank ++ older := by
        have he : gap + 1 + input.length + 1 = (gap + input.length + 1) + 1 := by omega
        rw [he]
        simpa only [List.append_assoc, List.singleton_append] using
          (congrArg (fun w : List Symbol => w ++ older)
            (List.replicate_succ' (n := gap + input.length + 1) (a := Symbol.blank))).symm
      rw [hr] at ht
      simpa only [tail, older, List.replicate_succ, List.cons_append] using ht

theorem run (h : Shape t) :
    ∃ k, k ≤ 2 * t.left.length + t.right.length + 3 ∧
      steps machine ⟨.running machine.start, t⟩ k = ⟨.halted .accept, output t⟩ := by
  cases h with
  | bits left b rest =>
      refine ⟨rest.length + 2, ?_, ?_⟩
      · simp only [List.map_cons, List.cons_append, fromRight, List.length_append, List.length_map,
          List.length_cons, List.length_nil]; omega
      · simpa only [output, List.map_cons, List.cons_append, fromRight, List.length_append,
          List.length_map, List.length_cons, List.length_nil] using bits_run left b rest
  | ending count s left hs hm =>
      refine ⟨2 * count + 3, ?_, ?_⟩
      · simp only [fromRight, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
      · simpa only [output, fromRight, List.length_nil, List.replicate_zero, List.nil_append] using
          ending_run count s left hs hm
  | exhausted used gap input left hu =>
      obtain ⟨k, hk, ht⟩ := exhausted_run used gap input left hu
      have hl : (fromRight (List.replicate used .zero ++ .mark :: left)
          (List.replicate gap .blank ++ .mark :: (input.map bitToSymbol ++ [.blank]))).left.length = used + left.length + 1 := by
        cases gap <;> simp [fromRight, List.replicate_succ, List.cons_append, Nat.add_assoc] <;> omega
      have hr : (fromRight (List.replicate used .zero ++ .mark :: left)
          (List.replicate gap .blank ++ .mark :: (input.map bitToSymbol ++ [.blank]))).right.length = gap + input.length + 1 := by
        cases gap <;> simp [fromRight, List.replicate_succ, List.cons_append, Nat.add_assoc] <;> omega
      refine ⟨k, by rw [hl, hr]; omega, ?_⟩
      rw [output, hr]
      cases gap <;> simpa only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, fromRight] using ht

end PNP.TM.ParserRightErase
