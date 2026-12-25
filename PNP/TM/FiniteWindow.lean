import PNP.TM.TapeWindow

/-! Exact finite snapshots of physical zipper tapes. Inside the stored window,
a machine action changes one indexed cell and moves the indexed head. The
interface preserves explicit blanks and all four symbols; no tape quotient
or abstract machine operation is introduced. -/
namespace PNP.TM.FiniteWindow

open SegmentScan

def cells (t : Tape) : List Symbol := t.left.reverse ++ t.head :: t.right
def position (t : Tape) : Nat := t.left.length

def restore (xs : List Symbol) (head : Nat) : Tape :=
  fromRight ((xs.take head).reverse) (xs.drop head)

theorem position_lt (t : Tape) : position t < (cells t).length := by
  simp only [position, cells, List.length_append, List.length_reverse, List.length_cons]
  omega

theorem read_cells (t : Tape) : (cells t)[position t]'(position_lt t) = t.read := by
  simp only [cells, position]
  rw [List.getElem_append_right (by simp)]
  simp [Tape.read]

theorem getAt_eq_getElem (xs : List Symbol) (i : Nat) (hi : i < xs.length) :
    Tape.getAt xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons s xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)

theorem getAt_read (t : Tape) : Tape.getAt (cells t) (position t) = t.read :=
  (getAt_eq_getElem _ _ (position_lt t)).trans (read_cells t)

/-- An indexed write is characterized by the new head cell and the frame
condition at every other coordinate. Equal lengths exclude hidden extra cells. -/
theorem set_iff (xs ys : List Symbol) (head : Nat) (s : Symbol)
    (hlen : ys.length = xs.length) (hh : head < xs.length) :
    ys = xs.set head s ↔ Tape.getAt ys head = s ∧
      ∀ i, i < xs.length → i ≠ head → Tape.getAt ys i = Tape.getAt xs i := by
  constructor
  · rintro rfl
    constructor
    · rw [getAt_eq_getElem _ _ (by simpa using hh), List.getElem_set]
      simp
    · intro i hi hne
      rw [getAt_eq_getElem _ _ (by simpa using hi), getAt_eq_getElem _ _ hi,
        List.getElem_set]
      simp [Ne.symm hne]
  · rintro ⟨hhv, hf⟩
    apply List.ext_getElem (hlen.trans List.length_set.symm)
    intro i hi hj
    have hix : i < xs.length := by rw [← hlen]; exact hi
    rw [List.getElem_set]
    by_cases he : head = i
    · subst i
      simpa only [getAt_eq_getElem ys head hi, ↓reduceIte] using hhv
    · simp only [he, ↓reduceIte]
      simpa only [getAt_eq_getElem ys i hi, getAt_eq_getElem xs i hix] using hf i hix (Ne.symm he)

theorem restore_cells (t : Tape) : restore (cells t) (position t) = t := by
  obtain ⟨L, s, R⟩ := t
  simp [restore, cells, position, fromRight]

theorem cells_restore (xs : List Symbol) (head : Nat) (h : head < xs.length) :
    cells (restore xs head) = xs := by
  unfold restore
  rw [List.drop_eq_getElem_cons h]
  simp only [fromRight, cells, List.reverse_reverse]
  rw [← List.drop_eq_getElem_cons h]
  exact List.take_append_drop head xs

theorem position_restore (xs : List Symbol) (head : Nat) (h : head < xs.length) :
    position (restore xs head) = head := by
  unfold restore
  rw [List.drop_eq_getElem_cons h]
  simp only [fromRight, position, List.length_reverse, List.length_take]
  omega

theorem injective {a b : Tape} (hc : cells a = cells b) (hp : position a = position b) : a = b := by
  rw [← restore_cells a, ← restore_cells b, hc, hp]

theorem write_cells (t : Tape) (s : Symbol) :
    cells (t.write s) = (cells t).set (position t) s := by
  simp only [cells, Tape.write, position]
  rw [List.set_append_right _ _ (by simp)]
  simp

def Fits (t : Tape) : Direction → Prop
  | .left => 0 < position t
  | .right => position t + 1 < (cells t).length
  | .stay => True

def nextPosition (head : Nat) : Direction → Nat
  | .left => head - 1
  | .right => head + 1
  | .stay => head

theorem move_cells (t : Tape) (d : Direction) (h : Fits t d) :
    cells (applyMove t d) = cells t := by
  obtain ⟨L, s, R⟩ := t
  cases d with
  | stay => rfl
  | left =>
      cases L with
      | nil => simp [Fits, position] at h
      | cons a L => simp [applyMove, Tape.moveLeft, cells, List.reverse_cons, List.append_assoc]
  | right =>
      cases R with
      | nil => simp [Fits, position, cells] at h
      | cons a R => simp [applyMove, Tape.moveRight, cells, List.reverse_cons, List.append_assoc]

theorem move_position (t : Tape) (d : Direction) (h : Fits t d) :
    position (applyMove t d) = nextPosition (position t) d := by
  obtain ⟨L, s, R⟩ := t
  cases d with
  | stay => rfl
  | left =>
      cases L with
      | nil => simp [Fits, position] at h
      | cons a L => simp [applyMove, Tape.moveLeft, position, nextPosition]
  | right => cases R <;> simp [applyMove, Tape.moveRight, position, nextPosition]

theorem fits_write (t : Tape) (s : Symbol) (d : Direction) : Fits (t.write s) d ↔ Fits t d := by
  cases d <;> simp [Fits, position, cells, Tape.write]

theorem action_cells (t : Tape) (s : Symbol) (d : Direction) (h : Fits t d) :
    cells (applyMove (t.write s) d) = (cells t).set (position t) s := by
  rw [move_cells _ d ((fits_write t s d).mpr h), write_cells]

theorem action_position (t : Tape) (s : Symbol) (d : Direction) (h : Fits t d) :
    position (applyMove (t.write s) d) = nextPosition (position t) d :=
  move_position (t.write s) d ((fits_write t s d).mpr h)

/-- A full physical tape action is equivalent to one indexed write and the
specified indexed head movement, provided the action stays in the window. -/
theorem action_iff (a b : Tape) (s : Symbol) (d : Direction) (h : Fits a d) :
    b = applyMove (a.write s) d ↔
      cells b = (cells a).set (position a) s ∧
      position b = nextPosition (position a) d := by
  constructor
  · rintro rfl
    exact ⟨action_cells a s d h, action_position a s d h⟩
  · rintro ⟨hc, hp⟩
    exact injective (hc.trans (action_cells a s d h).symm)
      (hp.trans (action_position a s d h).symm)

/-- One spare stored cell on each side suffices for every movement. -/
theorem fits_of_keepsEnds (t : Tape) (older later : List Symbol)
    (h : Tape.KeepsEnds 1 older later t) (d : Direction) : Fits t d := by
  obtain ⟨pre, post, hL, hR, hp, hq⟩ := h
  cases d with
  | stay => trivial
  | left => simp only [Fits, position, hL, List.length_append]; omega
  | right =>
      simp only [Fits, position, cells, hL, hR, List.length_append,
        List.length_reverse, List.length_cons]
      omega

end PNP.TM.FiniteWindow
