import PNP.TM.FramedFor

/-! Swap a unary register with the following empty register. Moving their
shared mark across the unary ones requires no allocation or output shift. -/

namespace PNP.TM.FramedZeroSwap

open PNP.Strings SegmentScan FramedOutput

def machine : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .right⟩
    | 1, .mark => ⟨.halted .accept, .mark, .left⟩
    | 1, .one => ⟨.running 2, .mark, .right⟩
    | 2, .one => ⟨.running 2, .one, .right⟩
    | 2, .mark => ⟨.running 3, .one, .left⟩
    | 3, .one => ⟨.running 3, .one, .left⟩
    | 3, .mark => ⟨.running 4, .mark, .left⟩
    | 4, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, _ => ⟨.halted .reject, s, .stay⟩

theorem positive (index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    steps machine ⟨.running machine.start, FramedFor.inputTape (index + 1) 0 word capacity left right⟩
      (2 * index + 5) = ⟨.halted .accept, FramedFor.inputTape 0 (index + 1) word capacity left right⟩ := by
  let rest := .mark :: (word.map bitToSymbol ++ List.replicate capacity Symbol.blank ++ right)
  have h0 : steps machine ⟨.running machine.start, FramedFor.inputTape (index + 1) 0 word capacity left right⟩ 2 =
      ⟨.running 2, fromRight (.mark :: .mark :: left) (List.replicate index .one ++ .mark :: rest)⟩ := rfl
  have h1 := scan_right machine 2 id (List.replicate index .one) (.mark :: .mark :: left) (.mark :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h1
  have h2 := step_left machine 2 .mark .one (.running 3) (List.replicate index .one ++ .mark :: .mark :: left) rest rfl
  have h3 := scan_left machine 3 id (List.replicate index .one) (.mark :: .mark :: left) (.one :: rest) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h3
  have h4 : steps machine ⟨.running 3, fromLeft (.mark :: .mark :: left) (List.replicate index .one ++ .one :: rest)⟩ 2 =
      ⟨.halted .accept, fromRight left (.mark :: .mark :: (List.replicate index .one ++ .one :: rest))⟩ := rfl
  have ht := chain (chain (chain (chain h0 h1) (k := 1) h2) h3) h4
  simpa [FramedFor.inputTape, rest, List.replicate_succ', List.append_assoc,
    Nat.two_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

theorem run (index : Nat) (word : BitString) (capacity : Nat) (left right : List Symbol) :
    ∃ k, k ≤ 2 * index + 3 ∧
      steps machine ⟨.running machine.start, FramedFor.inputTape index 0 word capacity left right⟩ k =
        ⟨.halted .accept, FramedFor.inputTape 0 index word capacity left right⟩ := by
  cases index with
  | zero => exact ⟨2, by decide, rfl⟩
  | succ index => exact ⟨2 * index + 5, by omega, positive index word capacity left right⟩

end PNP.TM.FramedZeroSwap
