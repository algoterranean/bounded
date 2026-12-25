import PNP.TM.RemoteAdd

/-! Transfer one unary cell from the second field to the first by moving their
shared mark. Acceptance reports a transfer; rejection reports an empty second
field. Both exits return to the outer anchor and preserve all other cells. -/

namespace PNP.TM.FramedTransfer

open PNP.Strings SegmentScan FramedOutput

def machine : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .one => ⟨.running 1, .one, .right⟩
    | 1, .mark => ⟨.running 2, .mark, .right⟩
    | 2, .one => ⟨.running 3, .mark, .left⟩
    | 3, .mark => ⟨.running 4, .one, .left⟩
    | 4, .one => ⟨.running 4, .one, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 2, .mark => ⟨.running 5, .mark, .left⟩
    | 5, .mark => ⟨.running 6, .mark, .left⟩
    | 6, .one => ⟨.running 6, .one, .left⟩
    | 6, .mark => ⟨.halted .reject, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem successor (before after : Nat) (word : BitString) (capacity : Nat)
    (left right : List Symbol) :
    steps machine ⟨.running machine.start,
      FramedFor.inputTape before (after + 1) word capacity left right⟩ (2 * before + 5) =
      ⟨.halted .accept, FramedFor.inputTape (before + 1) after word capacity left right⟩ := by
  let rest := List.replicate after Symbol.one ++ .mark ::
    (word.map bitToSymbol ++ List.replicate capacity .blank ++ right)
  have h0 := step_right machine 0 .mark .mark (.running 1) left
    (List.replicate before .one ++ .mark :: .one :: rest) rfl
  have h1 := scan_right machine 1 id (List.replicate before .one) (.mark :: left)
    (.mark :: .one :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 : steps machine
      ⟨.running 1, fromRight (List.replicate before .one ++ .mark :: left) (.mark :: .one :: rest)⟩ 3 =
      ⟨.running 4, fromLeft (List.replicate before .one ++ .mark :: left) (.one :: .mark :: rest)⟩ := by
    have ha : steps machine
        ⟨.running 1, fromRight (List.replicate before .one ++ .mark :: left) (.mark :: .one :: rest)⟩ 2 =
        ⟨.running 3, fromRight (List.replicate before .one ++ .mark :: left) (.mark :: .mark :: rest)⟩ := rfl
    exact chain ha (k := 1) (step_left machine 3 .mark .one (.running 4)
      (List.replicate before Symbol.one ++ .mark :: left) (.mark :: rest) rfl)
  have h3 := scan_left machine 4 id (List.replicate before .one) (.mark :: left)
    (.one :: .mark :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 : steps machine
      ⟨.running 4, fromLeft (.mark :: left) (List.replicate before .one ++ .one :: .mark :: rest)⟩ 1 =
      ⟨.halted .accept, fromRight left (.mark :: (List.replicate before .one ++ .one :: .mark :: rest))⟩ := rfl
  have ht := chain (chain (chain (chain (j := 1) h0 h1) h2) h3) h4
  simpa [FramedFor.inputTape, rest, List.replicate_succ (n := after), List.replicate_succ' (n := before),
    List.append_assoc, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem exhausted (before : Nat) (word : BitString) (capacity : Nat)
    (left right : List Symbol) :
    steps machine ⟨.running machine.start,
      FramedFor.inputTape before 0 word capacity left right⟩ (2 * before + 5) =
      ⟨.halted .reject, FramedFor.inputTape before 0 word capacity left right⟩ := by
  let rest := word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ right
  have h0 := step_right machine 0 .mark .mark (.running 1) left
    (List.replicate before .one ++ .mark :: .mark :: rest) rfl
  have h1 := scan_right machine 1 id (List.replicate before .one) (.mark :: left)
    (.mark :: .mark :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 : steps machine
      ⟨.running 1, fromRight (List.replicate before .one ++ .mark :: left) (.mark :: .mark :: rest)⟩ 3 =
      ⟨.running 6, fromLeft (List.replicate before .one ++ .mark :: left) (.mark :: .mark :: rest)⟩ := by
    have ha : steps machine
        ⟨.running 1, fromRight (List.replicate before .one ++ .mark :: left) (.mark :: .mark :: rest)⟩ 2 =
        ⟨.running 5, fromRight (List.replicate before .one ++ .mark :: left) (.mark :: .mark :: rest)⟩ := rfl
    exact chain ha (k := 1) (step_left machine 5 .mark .mark (.running 6)
      (List.replicate before Symbol.one ++ .mark :: left) (.mark :: rest) rfl)
  have h3 := scan_left machine 6 id (List.replicate before .one) (.mark :: left)
    (.mark :: .mark :: rest) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 : steps machine
      ⟨.running 6, fromLeft (.mark :: left) (List.replicate before .one ++ .mark :: .mark :: rest)⟩ 1 =
      ⟨.halted .reject, FramedFor.inputTape before 0 word capacity left right⟩ := rfl
  have ht := chain (chain (chain (chain (j := 1) h0 h1) h2) h3) h4
  simpa [FramedFor.inputTape, rest, Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

end PNP.TM.FramedTransfer
