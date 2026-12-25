import PNP.TM.SegmentScan

/-! Consume one cell of a remote unary counter and return to its delimiter.
Acceptance means "consumed one"; rejection on the specified layout means
"already empty". These are subroutine decisions, not language outcomes. -/

namespace PNP.TM.OuterCounter

open SegmentScan

/-- Left-zipper order at the remote delimiter: zero guard, spent zeros,
remaining ones, counter anchor, and arbitrary older workspace. -/
def frame (used remaining : Nat) (older : List Symbol) : List Symbol :=
  .zero :: (List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older)

def inputTape (used remaining : Nat) (older tail : List Symbol) : Tape :=
  fromRight (frame used remaining older) (.mark :: tail)

def machine : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero => ⟨.running 2, .zero, .left⟩
    | 2, .zero => ⟨.running 2, .zero, .left⟩
    | 2, .one => ⟨.running 3, .zero, .right⟩
    | 2, .mark => ⟨.running 4, .mark, .right⟩
    | 3, .zero => ⟨.running 3, .zero, .right⟩
    | 3, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 4, .zero => ⟨.running 4, .zero, .right⟩
    | 4, .mark => ⟨.halted .reject, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

private theorem enter (used remaining : Nat) (older tail : List Symbol) :
    steps machine ⟨.running machine.start, inputTape used remaining older tail⟩ (used + 2) =
      ⟨.running 2, fromLeft (List.replicate remaining .one ++ .mark :: older)
        (List.replicate used .zero ++ .zero :: .mark :: tail)⟩ := by
  have hf : steps machine ⟨.running machine.start, inputTape used remaining older tail⟩ 2 =
      ⟨.running 2, fromLeft (List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older)
        (.zero :: .mark :: tail)⟩ := by cases used <;> cases remaining <;> rfl
  have hs := scan_left machine 2 id (List.replicate used .zero)
    (List.replicate remaining .one ++ .mark :: older) (.zero :: .mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have ht := chain hf (by simpa [List.append_assoc] using hs)
  simpa [Nat.add_comm 2] using ht

theorem consume_exact (used remaining : Nat) (older tail : List Symbol) :
    steps machine ⟨.running machine.start, inputTape used (remaining + 1) older tail⟩ (2 * used + 5) =
      ⟨.halted .accept, inputTape (used + 1) remaining older tail⟩ := by
  have hf := enter used (remaining + 1) older tail
  have ho := step_right machine 2 .one .zero (.running 3)
    (List.replicate remaining .one ++ .mark :: older)
    (List.replicate used .zero ++ .zero :: .mark :: tail) rfl
  have hs := scan_right machine 3 id (List.replicate (used + 1) .zero)
    (.zero :: (List.replicate remaining .one ++ .mark :: older)) (.mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have he : steps machine ⟨.running 3, inputTape (used + 1) remaining older tail⟩ 1 =
      ⟨.halted .accept, inputTape (used + 1) remaining older tail⟩ := by rfl
  have ht := chain (chain hf (k := 1) ho) (k := used + 1) (by
    simpa only [List.length_replicate, List.map_id, List.replicate_succ', List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.reverse_replicate, List.nil_append,
      List.cons_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using hs)
  have ht' : steps machine ⟨.running machine.start, inputTape used (remaining + 1) older tail⟩
      (used + 2 + 1 + (used + 1)) =
      ⟨.running 3, inputTape (used + 1) remaining older tail⟩ := by
    simpa only [inputTape, frame, List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append] using ht
  have hu := chain ht' he
  rwa [show used + 2 + 1 + (used + 1) + 1 = 2 * used + 5 by omega] at hu

theorem empty_exact (used : Nat) (older tail : List Symbol) :
    steps machine ⟨.running machine.start, inputTape used 0 older tail⟩ (2 * used + 5) =
      ⟨.halted .reject, inputTape used 0 older tail⟩ := by
  have hf := enter used 0 older tail
  have hm := step_right machine 2 .mark .mark (.running 4) older
    (List.replicate used .zero ++ .zero :: .mark :: tail) rfl
  have hs := scan_right machine 4 id (List.replicate (used + 1) .zero)
    (.mark :: older) (.mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have he : steps machine ⟨.running 4, inputTape used 0 older tail⟩ 1 =
      ⟨.halted .reject, inputTape used 0 older tail⟩ := by rfl
  have ht := chain (chain hf (k := 1) hm) (k := used + 1) (by
    simpa only [List.length_replicate, List.map_id, List.replicate_succ', List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.reverse_replicate, List.nil_append,
      List.cons_append, List.append_assoc, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] using hs)
  have ht' : steps machine ⟨.running machine.start, inputTape used 0 older tail⟩
      (used + 2 + 1 + (used + 1)) = ⟨.running 4, inputTape used 0 older tail⟩ := by
    simpa only [inputTape, frame, List.replicate_zero, List.nil_append, List.append_assoc] using ht
  have hu := chain ht' he
  rwa [show used + 2 + 1 + (used + 1) + 1 = 2 * used + 5 by omega] at hu

end PNP.TM.OuterCounter
