import PNP.TM.SegmentScan

/-! Exact traversal of a uniform field and its closing delimiter. -/

namespace PNP.TM.UnaryFieldScan

open SegmentScan

theorem right (M : TM n) (q next : Fin n) (s : Symbol) (count : Nat)
    (older later : List Symbol)
    (hs : M.transition q s = ⟨.running q, s, .right⟩)
    (hm : M.transition q .mark = ⟨.running next, .mark, .right⟩) :
    steps M ⟨.running q, fromRight older (List.replicate count s ++ .mark :: later)⟩ (count + 1) =
      ⟨.running next, fromRight (.mark :: (List.replicate count s ++ older)) later⟩ := by
  have h := scan_right M q id (List.replicate count s) older (.mark :: later) (by
    intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha; exact hs)
  simp only [List.length_replicate, List.map_id, List.reverse_replicate] at h
  rw [steps_add, h]
  exact step_right M q .mark .mark (.running next) (List.replicate count s ++ older) later hm

theorem left (M : TM n) (q next : Fin n) (s w : Symbol) (count : Nat)
    (older later : List Symbol)
    (hs : M.transition q s = ⟨.running q, w, .left⟩)
    (hm : M.transition q .mark = ⟨.running next, .mark, .left⟩) :
    steps M ⟨.running q, fromLeft (List.replicate count s ++ .mark :: older) later⟩ (count + 1) =
      ⟨.running next, fromLeft older (.mark :: (List.replicate count w ++ later))⟩ := by
  have h := scan_left M q (fun _ => w) (List.replicate count s) (.mark :: older) later (by
    intro a ha; obtain ⟨_, rfl⟩ := List.mem_replicate.mp ha; exact hs)
  simp only [List.length_replicate, List.map_replicate, List.reverse_replicate] at h
  rw [steps_add, h]
  exact step_fromLeft M q .mark .mark (.running next) older (List.replicate count w ++ later) hm

end PNP.TM.UnaryFieldScan
