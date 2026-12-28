import PaperI

namespace G1307
open PaperI.Native

theorem oneHot_true_coordinate {n i j : Nat}
    (h : (oneHot n i).getD j false = true) : j = i := by
  by_cases hj : j < n
  · rw [oneHot_get hj] at h
    exact of_decide_eq_true h
  · have hlen : ¬ j < (oneHot n i).length := by
      rw [oneHot_length]
      exact hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hlen)] at h
    contradiction

theorem actual_group_at_most_one {n i j l : Nat}
    (hj : (oneHot n i).getD j false = true)
    (hl : (oneHot n i).getD l false = true) : j = l := by
  exact (oneHot_true_coordinate hj).trans (oneHot_true_coordinate hl).symm

theorem encoded_state_at_most_one (k : Kind) (q n T : Nat) (c : Config)
    {j l : Nat} (hj : (encodeWire k q n T c).state.getD j false = true)
    (hl : (encodeWire k q n T c).state.getD l false = true) : j = l := by
  exact actual_group_at_most_one (n := q+2) (i := c.state) hj hl

theorem encoded_input_head_at_most_one (k : Kind) (q n T : Nat) (c : Config)
    {j l : Nat} (hj : (encodeWire k q n T c).inputHead.getD j false = true)
    (hl : (encodeWire k q n T c).inputHead.getD l false = true) : j = l := by
  exact actual_group_at_most_one (n := n+2) (i := c.inputHead) hj hl

theorem encoded_work_head_at_most_one (k : Kind) (q n T : Nat) (c : Config)
    {w : List Bool} (hw : w ∈ (encodeWire k q n T c).workHeads)
    {j l : Nat} (hj : w.getD j false = true)
    (hl : w.getD l false = true) : j = l := by
  change w ∈ c.workHeads.map (oneHot (T+1)) at hw
  obtain ⟨i, _, he⟩ := List.mem_map.mp hw
  rw [←he] at hj hl
  exact actual_group_at_most_one hj hl

theorem decoded_clock_row_at_most_one {T i : Nat} {w : List Bool}
    (hd : decodeHot (T+1) w = some i)
    {j l : Nat} (hj : w.getD j false = true)
    (hl : w.getD l false = true) : j = l := by
  have he := (decodeHot_exact.mp hd).2
  rw [he] at hj hl
  exact actual_group_at_most_one hj hl

#print axioms encoded_work_head_at_most_one
#print axioms decoded_clock_row_at_most_one
#print axioms oneHot_true_coordinate
#print axioms actual_group_at_most_one
#print axioms encoded_state_at_most_one
#print axioms encoded_input_head_at_most_one
end G1307
