import PNP.TM.OuterCounter

/-! Restore spent counter cells while retaining the separate zero guard. -/

namespace PNP.TM.OuterCounterRestore

open SegmentScan

def machine : TM 5 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero => ⟨.running 2, .zero, .left⟩
    | 2, .zero => ⟨.running 2, .one, .left⟩
    | 2, .one => ⟨.running 3, .one, .right⟩
    | 2, .mark => ⟨.running 3, .mark, .right⟩
    | 3, .one => ⟨.running 3, .one, .right⟩
    | 3, .zero => ⟨.running 4, .zero, .right⟩
    | 4, .mark => ⟨.halted .accept, .mark, .stay⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem restore_exact (used remaining : Nat) (older tail : List Symbol) :
    steps machine ⟨.running machine.start, OuterCounter.inputTape used remaining older tail⟩ (2 * used + 5) =
      ⟨.halted .accept, OuterCounter.inputTape 0 (used + remaining) older tail⟩ := by
  have hf : steps machine ⟨.running machine.start, OuterCounter.inputTape used remaining older tail⟩ 2 =
      ⟨.running 2, fromLeft (List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older)
        (.zero :: .mark :: tail)⟩ := by cases used <;> cases remaining <;> rfl
  have hl := scan_left machine 2 (fun _ => .one) (List.replicate used .zero)
    (List.replicate remaining .one ++ .mark :: older) (.zero :: .mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have ht := chain hf (k := used) (by simpa [List.append_assoc] using hl)
  have hu : steps machine ⟨.running 2, fromLeft (List.replicate remaining .one ++ .mark :: older)
      (List.replicate used .one ++ .zero :: .mark :: tail)⟩ 1 =
      ⟨.running 3, fromRight (List.replicate remaining .one ++ .mark :: older)
        (List.replicate used .one ++ .zero :: .mark :: tail)⟩ := by
    cases remaining <;> cases used <;> rfl
  have hr := scan_right machine 3 id (List.replicate used .one)
    (List.replicate remaining .one ++ .mark :: older) (.zero :: .mark :: tail) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  have he : steps machine ⟨.running 3, fromRight
      (List.replicate used .one ++ List.replicate remaining .one ++ .mark :: older)
      (.zero :: .mark :: tail)⟩ 2 =
      ⟨.halted .accept, OuterCounter.inputTape 0 (used + remaining) older tail⟩ := by
    rw [List.replicate_append_replicate]
    rfl
  have hv := chain (chain ht hu) (k := used) (by simpa only
    [List.length_replicate, List.map_id, List.reverse_replicate, List.append_assoc] using hr)
  have hw := chain hv (k := 2) (by simpa only [List.append_assoc] using he)
  rwa [show 2 + used + 1 + used + 2 = 2 * used + 5 by omega] at hw

end PNP.TM.OuterCounterRestore
