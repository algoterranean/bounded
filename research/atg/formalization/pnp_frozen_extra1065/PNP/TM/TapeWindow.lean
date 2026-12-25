import PNP.TM.TapeEquivStep
import PNP.TM.SegmentScan

/-!
# Finite tape windows

Agreement through radius `r` includes the head and the first `r` cells in
each direction. A transition consumes at most one unit of this radius,
regardless of the written symbol. Thus arbitrary metadata outside a padded
window cannot change any read or control state during a bounded execution.
This is a semantic isolation theorem, not a workspace-allocation algorithm.
-/

namespace PNP.TM

namespace Tape

def AgreeWithin (radius : Nat) (a b : Tape) : Prop :=
  a.head = b.head ∧ ∀ i, i < radius →
    getAt a.left i = getAt b.left i ∧ getAt a.right i = getAt b.right i

theorem AgreeWithin.mono {a b : Tape} {r s : Nat}
    (h : AgreeWithin r a b) (hs : s ≤ r) : AgreeWithin s a b :=
  ⟨h.1, fun i hi => h.2 i (Nat.lt_of_lt_of_le hi hs)⟩

theorem AgreeWithin.write {a b : Tape} {r : Nat}
    (h : AgreeWithin r a b) (s : Symbol) : AgreeWithin r (a.write s) (b.write s) :=
  ⟨rfl, h.2⟩

theorem AgreeWithin.moveLeft {a b : Tape} {r : Nat}
    (h : AgreeWithin (r + 1) a b) : AgreeWithin r a.moveLeft b.moveLeft := by
  rw [Tape.moveLeft_eq, Tape.moveLeft_eq]
  refine ⟨(h.2 0 (by omega)).1, ?_⟩
  intro i hi
  constructor
  · simpa only [Tape.getAt_tail] using (h.2 (i + 1) (by omega)).1
  · cases i with
    | zero => exact h.1
    | succ i => exact (h.2 i (by omega)).2

theorem AgreeWithin.moveRight {a b : Tape} {r : Nat}
    (h : AgreeWithin (r + 1) a b) : AgreeWithin r a.moveRight b.moveRight := by
  rw [Tape.moveRight_eq, Tape.moveRight_eq]
  refine ⟨(h.2 0 (by omega)).2, ?_⟩
  intro i hi
  constructor
  · cases i with
    | zero => exact h.1
    | succ i => exact (h.2 i (by omega)).1
  · simpa only [Tape.getAt_tail] using (h.2 (i + 1) (by omega)).2

/-- Both protected suffixes remain strictly off the head, with at least
    `radius` intermediate cells on each side. Lists are nearest-cell first. -/
def KeepsEnds (radius : Nat) (older later : List Symbol) (t : Tape) : Prop :=
  ∃ pre post, t.left = pre ++ older ∧ t.right = post ++ later ∧
    radius ≤ pre.length ∧ radius ≤ post.length

theorem KeepsEnds.mono {t : Tape} {older later : List Symbol} {r s : Nat}
    (h : KeepsEnds r older later t) (hs : s ≤ r) : KeepsEnds s older later t := by
  obtain ⟨pre, post, hL, hR, hp, hq⟩ := h
  exact ⟨pre, post, hL, hR, Nat.le_trans hs hp, Nat.le_trans hs hq⟩

theorem KeepsEnds.write {t : Tape} {older later : List Symbol} {r : Nat}
    (h : KeepsEnds r older later t) (s : Symbol) : KeepsEnds r older later (t.write s) := h

theorem KeepsEnds.moveLeft {t : Tape} {older later : List Symbol} {r : Nat}
    (h : KeepsEnds (r + 1) older later t) : KeepsEnds r older later t.moveLeft := by
  obtain ⟨L, s, R⟩ := t
  obtain ⟨pre, post, hL, hR, hp, hq⟩ := h
  simp only at hL hR
  subst L
  subst R
  cases pre with
  | nil => simp at hp
  | cons a pre =>
    refine ⟨pre, s :: post, rfl, rfl, ?_, ?_⟩ <;> simp only [List.length_cons] at * <;> omega

theorem KeepsEnds.moveRight {t : Tape} {older later : List Symbol} {r : Nat}
    (h : KeepsEnds (r + 1) older later t) : KeepsEnds r older later t.moveRight := by
  obtain ⟨L, s, R⟩ := t
  obtain ⟨pre, post, hL, hR, hp, hq⟩ := h
  simp only at hL hR
  subst L
  subst R
  cases post with
  | nil => simp at hq
  | cons a post =>
    refine ⟨s :: pre, post, rfl, rfl, ?_, ?_⟩ <;> simp only [List.length_cons] at * <;> omega

end Tape

theorem applyMove_agreeWithin {a b : Tape} {r : Nat}
    (h : Tape.AgreeWithin (r + 1) a b) (d : Direction) :
    Tape.AgreeWithin r (applyMove a d) (applyMove b d) := by
  cases d with
  | left => exact h.moveLeft
  | right => exact h.moveRight
  | stay => exact h.mono (by omega)

theorem applyMove_keepsEnds {t : Tape} {older later : List Symbol} {r : Nat}
    (h : Tape.KeepsEnds (r + 1) older later t) (d : Direction) :
    Tape.KeepsEnds r older later (applyMove t d) := by
  cases d with
  | left => exact h.moveLeft
  | right => exact h.moveRight
  | stay => exact h.mono (by omega)

theorem step_agreeWithin (M : TM n) {a b : Config n} {r : Nat}
    (hs : a.state = b.state) (ht : Tape.AgreeWithin (r + 1) a.tape b.tape) :
    (step M a).state = (step M b).state ∧
      Tape.AgreeWithin r (step M a).tape (step M b).tape := by
  obtain ⟨sa, ta⟩ := a
  obtain ⟨sb, tb⟩ := b
  simp only at hs ht
  subst sb
  cases sa with
  | halted _ => exact ⟨rfl, ht.mono (by omega)⟩
  | running q =>
    have hr : ta.read = tb.read := ht.1
    simp only [step, hr]
    exact ⟨True.intro, applyMove_agreeWithin (ht.write _) _⟩

theorem steps_agreeWithin (M : TM n) (s : MachineState n) {a b : Tape}
    (r k : Nat) (h : Tape.AgreeWithin (r + k) a b) :
    (steps M ⟨s, a⟩ k).state = (steps M ⟨s, b⟩ k).state ∧
      Tape.AgreeWithin r (steps M ⟨s, a⟩ k).tape (steps M ⟨s, b⟩ k).tape := by
  induction k generalizing r with
  | zero => exact ⟨rfl, h⟩
  | succ k ih =>
    have hh := ih (r + 1) (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
    exact step_agreeWithin M hh.1 hh.2

namespace TapeWindow

open PNP.Strings SegmentScan

/-- One extra blank on each side makes the head safe even for empty input.
    The two marks and everything beyond them are external metadata. -/
def tape (input : BitString) (clock : Nat) (older later : List Symbol) : Tape :=
  fromRight (List.replicate (clock + 1) .blank ++ .mark :: older)
    (input.map bitToSymbol ++ List.replicate (clock + 1) .blank ++ .mark :: later)

private theorem getAt_blanks (padding : Nat) (tail : List Symbol) (i : Nat)
    (hi : i < padding) : Tape.getAt (List.replicate padding .blank ++ tail) i = .blank := by
  induction padding generalizing i with
  | zero => omega
  | succ padding ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by omega)

private theorem getAt_padded (word tail : List Symbol) (padding i : Nat)
    (hi : i < word.length + padding) :
    Tape.getAt (word ++ List.replicate padding .blank ++ tail) i = Tape.getAt word i := by
  induction word generalizing i with
  | nil => exact getAt_blanks padding tail i (by simpa using hi)
  | cons s word ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp only [List.length_cons] at hi; omega)

theorem agrees_initial (input : BitString) (clock : Nat) (older later : List Symbol) :
    Tape.AgreeWithin clock (tape input clock older later) (initTape input) := by
  cases input with
  | nil =>
    refine ⟨rfl, fun i hi => ?_⟩
    constructor
    · exact getAt_blanks (clock + 1) (.mark :: older) i (by omega)
    · exact getAt_blanks clock (.mark :: later) i hi
  | cons b input =>
    refine ⟨rfl, fun i hi => ?_⟩
    constructor
    · exact getAt_blanks (clock + 1) (.mark :: older) i (by omega)
    · exact getAt_padded (input.map bitToSymbol) (.mark :: later) (clock + 1) i (by omega)

theorem keepsEnds (input : BitString) (clock : Nat) (older later : List Symbol) :
    Tape.KeepsEnds clock (.mark :: older) (.mark :: later) (tape input clock older later) := by
  cases input with
  | nil =>
    exact ⟨List.replicate (clock + 1) .blank, List.replicate clock .blank,
      rfl, rfl, by simp, by simp⟩
  | cons b input =>
    refine ⟨List.replicate (clock + 1) .blank,
      input.map bitToSymbol ++ List.replicate (clock + 1) .blank, rfl, rfl, by simp, ?_⟩
    simp only [List.length_append, List.length_map, List.length_replicate]
    omega

end TapeWindow
end PNP.TM
