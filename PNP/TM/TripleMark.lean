import PNP.TM.SegmentScan
import PNP.TM.BoundedComposition

/-! Three-mark navigation through workspace that may contain isolated marks
and pairs of marks. `Route` records the scanner's control state, including at
segment boundaries; it cannot silently assume that joined segments are safe. -/

namespace PNP.TM.TripleMark

open SegmentScan

def delimiter : List Symbol := [.mark, .mark, .mark]

/-- A scan that has not yet encountered three consecutive marks. The control
state is the number of consecutive marks most recently encountered. -/
inductive Route : Fin 3 → List Symbol → Fin 3 → Prop
  | nil (q) : Route q [] q
  | clean {q word r} (s) (hs : s ≠ .mark) : Route 0 word r → Route q (s :: word) r
  | mark0 {word r} : Route 1 word r → Route 0 (.mark :: word) r
  | mark1 {word r} : Route 2 word r → Route 1 (.mark :: word) r

theorem Route.append (h : Route q word r) (g : Route r tail u) :
    Route q (word ++ tail) u := by
  induction h with
  | nil => exact g
  | clean s hs _ ih => exact .clean s hs (ih g)
  | mark0 _ ih => exact .mark0 (ih g)
  | mark1 _ ih => exact .mark1 (ih g)

theorem Route.replicate (s : Symbol) (hs : s ≠ .mark) (count : Nat) :
    Route 0 (List.replicate count s) 0 := by
  induction count with
  | zero => exact .nil 0
  | succ count ih => exact .clean s hs ih

theorem Route.replicate_pos (s : Symbol) (hs : s ≠ .mark) (count : Nat) (q : Fin 3) :
    Route q (List.replicate (count + 1) s) 0 :=
  .clean s hs (Route.replicate s hs count)

theorem Route.no_delimiter (h : Route q (delimiter ++ tail) r) : False := by
  cases h with
  | clean s hs => exact hs rfl
  | mark0 h => cases h with
    | clean s hs => exact hs rfl
    | mark1 h => cases h with
      | clean s hs => exact hs rfl
  | mark1 h => cases h with
    | clean s hs => exact hs rfl

theorem Route.split (h : Route q (lead ++ tail) r) :
    ∃ u, Route q lead u ∧ Route u tail r := by
  induction lead generalizing q with
  | nil => exact ⟨q, .nil q, h⟩
  | cons s lead ih =>
      cases h with
      | clean s hs h =>
          obtain ⟨u, hp, ht⟩ := ih h
          exact ⟨u, .clean s hs hp, ht⟩
      | mark0 h =>
          obtain ⟨u, hp, ht⟩ := ih h
          exact ⟨u, .mark0 hp, ht⟩
      | mark1 h =>
          obtain ⟨u, hp, ht⟩ := ih h
          exact ⟨u, .mark1 hp, ht⟩

theorem Route.no_triple_infix (h : Route q word r)
    (heq : word = lead ++ delimiter ++ tail) : False := by
  rw [heq, List.append_assoc] at h
  obtain ⟨_, _, ht⟩ := h.split
  exact ht.no_delimiter

def scanner (direction : Direction) : TM 3 where
  start := 0
  transition := fun q s => match s with
    | .mark => match q.val with
      | 0 => ⟨.running 1, s, direction⟩
      | 1 => ⟨.running 2, s, direction⟩
      | _ => ⟨.halted .accept, s, .stay⟩
    | _ => ⟨.running 0, s, direction⟩

private theorem chain {c d e : Config n} {M : TM n} {j k : Nat}
    (h : steps M c j = d) (g : steps M d k = e) : steps M c (j + k) = e := by
  rw [steps_add, h, g]

theorem scan_right (h : Route q word r) (left tail : List Symbol) :
    steps (scanner .right) ⟨.running q, fromRight left (word ++ tail)⟩ word.length =
      ⟨.running r, fromRight (word.reverse ++ left) tail⟩ := by
  induction h generalizing left with
  | nil => rfl
  | @clean q word r s hs h ih =>
      have ht := step_right (scanner .right) q s s (.running 0) left (word ++ tail)
        (by cases s <;> simp_all [scanner])
      have hu := chain (j := 1) ht (ih (s :: left))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hu
  | @mark0 word r h ih =>
      have ht := step_right (scanner .right) 0 .mark .mark (.running 1) left (word ++ tail) rfl
      have hu := chain (j := 1) ht (ih (.mark :: left))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hu
  | @mark1 word r h ih =>
      have ht := step_right (scanner .right) 1 .mark .mark (.running 2) left (word ++ tail) rfl
      have hu := chain (j := 1) ht (ih (.mark :: left))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hu

theorem scan_left (h : Route q word r) (left tail : List Symbol) :
    steps (scanner .left) ⟨.running q, fromLeft (word ++ left) tail⟩ word.length =
      ⟨.running r, fromLeft left (word.reverse ++ tail)⟩ := by
  induction h generalizing tail with
  | nil => rfl
  | @clean q word r s hs h ih =>
      have ht := step_fromLeft (scanner .left) q s s (.running 0) (word ++ left) tail
        (by cases s <;> simp_all [scanner])
      have hu := chain (j := 1) ht (ih (s :: tail))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hu
  | @mark0 word r h ih =>
      have ht := step_fromLeft (scanner .left) 0 .mark .mark (.running 1) (word ++ left) tail rfl
      have hu := chain (j := 1) ht (ih (.mark :: tail))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hu
  | @mark1 word r h ih =>
      have ht := step_fromLeft (scanner .left) 1 .mark .mark (.running 2) (word ++ left) tail rfl
      have hu := chain (j := 1) ht (ih (.mark :: tail))
      simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hu

theorem find_right (h : Route 0 word 0) (left tail : List Symbol) :
    steps (scanner .right) ⟨.running 0, fromRight left (word ++ delimiter ++ tail)⟩
      (word.length + 3) =
      ⟨.halted .accept, fromRight (.mark :: .mark :: (word.reverse ++ left)) (.mark :: tail)⟩ := by
  have hs := scan_right h left (delimiter ++ tail)
  have he : steps (scanner .right)
      ⟨.running 0, fromRight (word.reverse ++ left) (delimiter ++ tail)⟩ 3 =
      ⟨.halted .accept, fromRight (.mark :: .mark :: (word.reverse ++ left)) (.mark :: tail)⟩ := by
    rfl
  simpa [List.append_assoc] using chain hs he

theorem find_left (h : Route 0 word 0) (left tail : List Symbol) :
    steps (scanner .left) ⟨.running 0, fromLeft (word ++ delimiter ++ left) tail⟩
      (word.length + 3) =
      ⟨.halted .accept, fromLeft (.mark :: left) (.mark :: .mark :: (word.reverse ++ tail))⟩ := by
  have hs := scan_left h (delimiter ++ left) tail
  have he : steps (scanner .left)
      ⟨.running 0, fromLeft (delimiter ++ left) (word.reverse ++ tail)⟩ 3 =
      ⟨.halted .accept, fromLeft (.mark :: left) (.mark :: .mark :: (word.reverse ++ tail))⟩ := by
    rfl
  simpa [List.append_assoc] using chain hs he

end PNP.TM.TripleMark
