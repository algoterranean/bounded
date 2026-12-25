import PNP.TM.SegmentScan
import PNP.TM.TapeEquivStep

/-! Spend one permission in a mixed-radix unary counter. The inner field
has fixed width W; an outer permission refills it with W permissions.
Spent cells become zeros, so both fields keep their original positions. -/

namespace PNP.TM.ProductCounter

open SegmentScan

def outer (used remaining : Nat) (older : List Symbol) : List Symbol :=
  List.replicate used .zero ++ List.replicate remaining .one ++ .mark :: older

def frame (outerUsed outerRemaining innerUsed innerRemaining : Nat) (older : List Symbol) : List Symbol :=
  List.replicate innerUsed .zero ++ List.replicate innerRemaining .one ++ .mark :: outer outerUsed outerRemaining older

def layout (outerUsed outerRemaining innerUsed innerRemaining : Nat) (older later : List Symbol) : Tape :=
  fromRight (frame outerUsed outerRemaining innerUsed innerRemaining older) (.mark :: later)

def machine : TM 7 where
  start := 0
  transition := fun q s => match q.val, s with
    | 0, .mark => ⟨.running 1, .mark, .left⟩
    | 1, .zero => ⟨.running 1, .zero, .left⟩
    | 1, .one => ⟨.running 2, .zero, .right⟩
    | 1, .mark => ⟨.running 3, .mark, .left⟩
    | 2, .zero => ⟨.running 2, .zero, .right⟩
    | 2, .mark => ⟨.halted .accept, .mark, .stay⟩
    | 3, .zero => ⟨.running 3, .zero, .left⟩
    | 3, .one => ⟨.running 4, .zero, .right⟩
    | 4, .zero => ⟨.running 4, .zero, .right⟩
    | 4, .mark => ⟨.running 5, .mark, .right⟩
    | 5, .zero => ⟨.running 5, .one, .right⟩
    | 5, .mark => ⟨.running 6, .mark, .left⟩
    | 6, .one => ⟨.running 2, .zero, .right⟩
    | _, s => ⟨.halted .reject, s, .stay⟩

private theorem chain {c d e : Config n} {M : TM n} {i j : Nat}
    (h : steps M c i = d) (g : steps M d j = e) : steps M c (i + j) = e := by
  rw [steps_add, h, g]

theorem enter (outerUsed outerRemaining innerUsed innerRemaining : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, layout outerUsed outerRemaining innerUsed innerRemaining older later⟩ (innerUsed + 1) =
      ⟨.running 1, fromLeft (List.replicate innerRemaining .one ++ .mark :: outer outerUsed outerRemaining older)
        (List.replicate innerUsed .zero ++ .mark :: later)⟩ := by
  have h0 := step_left machine 0 .mark .mark (.running 1)
    (frame outerUsed outerRemaining innerUsed innerRemaining older) later rfl
  have h1 := scan_left machine 1 id (List.replicate innerUsed .zero)
    (List.replicate innerRemaining .one ++ .mark :: outer outerUsed outerRemaining older) (.mark :: later) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [frame, List.append_assoc] at h0
  simpa [layout, frame, List.append_assoc, Nat.add_comm] using chain (i := 1) h0 h1

theorem consume (outerUsed outerRemaining innerUsed innerRemaining : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, layout outerUsed outerRemaining innerUsed (innerRemaining + 1) older later⟩
      (2 * innerUsed + 3) =
      ⟨.halted .accept, layout outerUsed outerRemaining (innerUsed + 1) innerRemaining older later⟩ := by
  let O := List.replicate innerRemaining Symbol.one ++ .mark :: outer outerUsed outerRemaining older
  have h0 := enter outerUsed outerRemaining innerUsed (innerRemaining + 1) older later
  have h1 := step_right machine 1 .one .zero (.running 2) O
    (List.replicate innerUsed .zero ++ .mark :: later) rfl
  have h2 := scan_right machine 2 id (List.replicate innerUsed .zero) (.zero :: O) (.mark :: later) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h2
  have h3 : steps machine ⟨.running 2, fromRight (List.replicate innerUsed .zero ++ .zero :: O) (.mark :: later)⟩ 1 =
      ⟨.halted .accept, layout outerUsed outerRemaining (innerUsed + 1) innerRemaining older later⟩ := by
    simp only [layout, frame, List.replicate_succ', List.append_assoc, List.singleton_append, O]
    rfl
  simpa only [show innerUsed + 1 + 1 + innerUsed + 1 = 2 * innerUsed + 3 by omega] using
    chain (chain (chain h0 (j := 1) h1) h2) h3

theorem refill (outerUsed outerRemaining width : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, layout outerUsed (outerRemaining + 1) (width + 1) 0 older later⟩
      (2 * (width + 1) + 2 * outerUsed + 7) =
      ⟨.halted .accept, layout (outerUsed + 1) outerRemaining 1 width older later⟩ := by
  let I := List.replicate (width + 1) Symbol.zero ++ .mark :: later
  let O := List.replicate outerRemaining Symbol.one ++ .mark :: older
  have h0 := enter outerUsed (outerRemaining + 1) (width + 1) 0 older later
  have h1 := step_fromLeft machine 1 .mark .mark (.running 3) (outer outerUsed (outerRemaining + 1) older) I rfl
  have h2 := scan_left machine 3 id (List.replicate outerUsed .zero) (.one :: O) (.mark :: I) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h2
  have h3 := step_right machine 3 .one .zero (.running 4) O (List.replicate outerUsed .zero ++ .mark :: I) rfl
  have h4 := scan_right machine 4 id (List.replicate outerUsed .zero) (.zero :: O) (.mark :: I) (by
    intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h4
  have ho : List.replicate outerUsed Symbol.zero ++ .zero :: O = outer (outerUsed + 1) outerRemaining older := by
    simp only [outer, List.replicate_succ', List.append_assoc, List.cons_append, List.nil_append, O]
  have h5 := step_right machine 4 .mark .mark (.running 5) (outer (outerUsed + 1) outerRemaining older) I rfl
  have h6 := scan_right machine 5 (fun _ => .one) (List.replicate (width + 1) .zero)
    (.mark :: outer (outerUsed + 1) outerRemaining older) (.mark :: later) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_replicate, List.reverse_replicate, List.length_replicate] at h6
  have h7 : steps machine ⟨.running 5, fromRight
      (List.replicate (width + 1) .one ++ .mark :: outer (outerUsed + 1) outerRemaining older) (.mark :: later)⟩ 3 =
      ⟨.halted .accept, layout (outerUsed + 1) outerRemaining 1 width older later⟩ := by rfl
  simp only [outer, List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append, List.append_assoc] at h0 h1
  have ht := chain (chain (chain (chain (chain (chain (chain h0 (j := 1) h1) h2) (j := 1) h3) h4)
    (j := 1) (by simpa only [ho] using h5)) h6) h7
  simpa only [show width + 1 + 1 + 1 + outerUsed + 1 + outerUsed + 1 + (width + 1) + 3 =
    2 * (width + 1) + 2 * outerUsed + 7 by omega] using ht

theorem empty (outerUsed width : Nat) (older later : List Symbol) :
    steps machine ⟨.running 0, layout outerUsed 0 width 0 older later⟩ (width + outerUsed + 3) =
      ⟨.halted .reject, fromLeft (.mark :: older)
        (List.replicate outerUsed .zero ++ .mark :: (List.replicate width .zero ++ .mark :: later))⟩ := by
  have h0 := enter outerUsed 0 width 0 older later
  have h1 := step_fromLeft machine 1 .mark .mark (.running 3) (outer outerUsed 0 older)
    (List.replicate width .zero ++ .mark :: later) rfl
  have h2 := scan_left machine 3 id (List.replicate outerUsed .zero) (.mark :: older)
    (.mark :: (List.replicate width .zero ++ .mark :: later)) (by
      intro s hs; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hs; rfl)
  simp only [List.map_id, List.reverse_replicate, List.length_replicate] at h2
  have h3 : steps machine ⟨.running 3, fromLeft (.mark :: older)
      (List.replicate outerUsed .zero ++ .mark :: (List.replicate width .zero ++ .mark :: later))⟩ 1 =
      ⟨.halted .reject, fromLeft (.mark :: older)
        (List.replicate outerUsed .zero ++ .mark :: (List.replicate width .zero ++ .mark :: later))⟩ := by cases older <;> rfl
  simp only [outer, List.replicate_zero, List.nil_append, List.append_nil] at h0 h1
  simpa only [show width + 1 + 1 + outerUsed + 1 = width + outerUsed + 3 by omega] using
    chain (chain (chain h0 (j := 1) h1) h2) h3

/-- The two fixed-width fields, nearest-to-head counts first in each field. -/
structure Digits where
  outerUsed : Nat
  outerRemaining : Nat
  innerUsed : Nat
  innerRemaining : Nat
  deriving DecidableEq, Repr

def Digits.height (c : Digits) : Nat := c.outerUsed + c.outerRemaining
def Digits.width (c : Digits) : Nat := c.innerUsed + c.innerRemaining
def Digits.credit (c : Digits) : Nat := c.outerRemaining * c.width + c.innerRemaining

inductive Spend : Digits → Digits → Prop
  | consume (ou remaining iu inner : Nat) :
      Spend ⟨ou, remaining, iu, inner + 1⟩ ⟨ou, remaining, iu + 1, inner⟩
  | refill (ou remaining width : Nat) :
      Spend ⟨ou, remaining + 1, width + 1, 0⟩ ⟨ou + 1, remaining, 1, width⟩

theorem Spend.width {c d : Digits} (h : Spend c d) : d.width = c.width := by
  cases h <;> simp only [Digits.width] <;> omega

theorem Spend.height {c d : Digits} (h : Spend c d) : d.height = c.height := by
  cases h <;> simp only [Digits.height] <;> omega

theorem Spend.credit {c d : Digits} (h : Spend c d) : d.credit + 1 = c.credit := by
  have hw := h.width
  unfold Digits.credit
  rw [hw]
  cases h <;> simp only [Digits.width, Nat.add_mul, Nat.one_mul, Nat.add_zero] <;> omega

theorem available (c : Digits) (hw : 0 < c.width) (hc : 0 < c.credit) : ∃ d, Spend c d := by
  rcases c with ⟨ou, remaining, iu, inner⟩
  cases inner with
  | succ inner => exact ⟨_, .consume ou remaining iu inner⟩
  | zero =>
    cases remaining with
    | zero => simp [Digits.credit] at hc
    | succ remaining =>
      cases iu with
      | zero => simp [Digits.width] at hw
      | succ iu => exact ⟨_, .refill ou remaining iu⟩

theorem exhausted_digits (c : Digits) (hw : 0 < c.width) (hc : c.credit = 0) :
    c.outerRemaining = 0 ∧ c.innerRemaining = 0 := by
  by_cases h : c.outerRemaining = 0
  · unfold Digits.credit at hc
    exact ⟨h, by omega⟩
  · have hm := Nat.mul_pos (show 0 < c.outerRemaining by omega) hw
    unfold Digits.credit at hc
    omega

end PNP.TM.ProductCounter
