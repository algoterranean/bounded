import PNP.Strings

/-!
# Turing Machine Tape (Zipper Representation)

The tape of a Turing machine is conceptually infinite in both directions,
with all but finitely many cells holding `blank`. We represent it as a
*zipper*: two lists (extending left and right from the head) plus the
symbol currently under the head.

## Representation

```
       ... blank | s₂ | s₁ | H | r₁ | r₂ | blank ...
                  ──────────  ↑   ────────
                   left (rev)     right
                                  head
```

`left` is stored REVERSED: the head of the `left` list is `s₁`, the symbol
immediately to the left of the head. Cells beyond the lists are implicitly
`blank`, so two tapes that differ only in trailing blanks denote the same
configuration. We capture this with the equivalence relation `TapeEquiv`.

## Key Insights
- The zipper is a Huet-style functional representation of an infinite tape.
- Equality of tapes is too strong; we use a coarser equivalence that ignores
  trailing blanks (matching the abstract "infinite tape" semantics).
- `moveLeft (moveRight t) ≡ t` only up to this equivalence, not on the nose:
  moving right off a finite list and then back leaves an explicit blank.
-/

namespace PNP.TM

-- ============================================================================
-- Section 1: Symbols
-- ============================================================================

/-- Tape alphabet: binary, blank, and a dedicated `mark` symbol.

    The `mark` symbol is the WTF Wave 2 addition for SMN discharge: it
    serves as a position-tracking sentinel that's distinguishable from
    both x's bits (zero/one) and structural blanks. Most gadgets that
    pre-date Wave 2 ignore `mark` entirely (it triggers default behavior
    like `blank`); only the counter-prepender machinery actively
    distinguishes it. -/
inductive Symbol where
  | zero  : Symbol
  | one   : Symbol
  | blank : Symbol
  | mark  : Symbol
  deriving DecidableEq, Repr

-- ============================================================================
-- Section 2: The Tape Structure
-- ============================================================================

/-- A tape: two lists flanking the cell under the head. -/
structure Tape where
  left  : List Symbol   -- stored reversed: `left.head!` is adjacent to `head`
  head  : Symbol
  right : List Symbol
  deriving Repr

namespace Tape

/-- Move the read head one cell to the left. If the left list is empty,
    a fresh `blank` becomes the new head. -/
def moveLeft (t : Tape) : Tape :=
  match t.left with
  | []        => { left := [], head := Symbol.blank, right := t.head :: t.right }
  | s :: rest => { left := rest, head := s,         right := t.head :: t.right }

/-- Move the read head one cell to the right. If the right list is empty,
    a fresh `blank` becomes the new head. -/
def moveRight (t : Tape) : Tape :=
  match t.right with
  | []        => { left := t.head :: t.left, head := Symbol.blank, right := [] }
  | r :: rest => { left := t.head :: t.left, head := r,             right := rest }

/-- Overwrite the cell under the head. -/
def write (t : Tape) (s : Symbol) : Tape := { t with head := s }

/-- Read the cell under the head. -/
def read (t : Tape) : Symbol := t.head

-- ============================================================================
-- Section 3: List Equivalence Up To Trailing Blanks
--
-- We compare lists pointwise by position, treating out-of-bounds positions
-- as `blank`. This makes `[s, blank]` equivalent to `[s]`, for example.
-- ============================================================================

/-- Index into a list, returning `blank` for out-of-bounds positions. -/
def getAt : List Symbol → Nat → Symbol
  | [],        _     => Symbol.blank
  | s :: _,    0     => s
  | _ :: rest, n + 1 => getAt rest n

/-- Two lists agree as "infinite tape sides" iff they agree pointwise
    (with blanks past the end). -/
def ListEquiv (xs ys : List Symbol) : Prop := ∀ n, getAt xs n = getAt ys n

/-- Two tapes are equivalent iff their heads match and their sides
    agree as infinite sequences. -/
def TapeEquiv (t₁ t₂ : Tape) : Prop :=
  t₁.head = t₂.head ∧ ListEquiv t₁.left t₂.left ∧ ListEquiv t₁.right t₂.right

-- ============================================================================
-- Section 4: Equivalence Relation Properties
-- ============================================================================

namespace ListEquiv

protected theorem refl (xs : List Symbol) : ListEquiv xs xs :=
  fun _ => rfl

protected theorem symm {xs ys : List Symbol} (h : ListEquiv xs ys) :
    ListEquiv ys xs :=
  fun n => (h n).symm

protected theorem trans {xs ys zs : List Symbol}
    (h₁ : ListEquiv xs ys) (h₂ : ListEquiv ys zs) : ListEquiv xs zs :=
  fun n => (h₁ n).trans (h₂ n)

/-- A trailing blank is invisible to `getAt`. -/
theorem blank_nil : ListEquiv [Symbol.blank] [] := by
  intro n
  cases n with
  | zero   => rfl
  | succ _ => rfl

end ListEquiv

namespace TapeEquiv

protected theorem refl (t : Tape) : TapeEquiv t t :=
  ⟨rfl, ListEquiv.refl _, ListEquiv.refl _⟩

protected theorem symm {t₁ t₂ : Tape} (h : TapeEquiv t₁ t₂) : TapeEquiv t₂ t₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

protected theorem trans {t₁ t₂ t₃ : Tape}
    (h₁ : TapeEquiv t₁ t₂) (h₂ : TapeEquiv t₂ t₃) : TapeEquiv t₁ t₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

end TapeEquiv

-- ============================================================================
-- Section 5: Movement Properties
--
-- `moveLeft` and `moveRight` are inverses up to trailing blanks. When the
-- side we're moving onto is empty, a blank is materialized — undoing the
-- move leaves the blank behind, which is why we need `TapeEquiv` rather
-- than `=`.
-- ============================================================================

/-- Moving right then left returns to a tape equivalent to the original. -/
theorem moveLeft_moveRight : ∀ t : Tape, TapeEquiv (moveLeft (moveRight t)) t
  | ⟨L, _, []⟩      =>
      -- moveRight gives ⟨H :: L, blank, []⟩; moveLeft gives ⟨L, H, [blank]⟩
      ⟨rfl, ListEquiv.refl L, ListEquiv.blank_nil⟩
  | ⟨_, _, _ :: _⟩  =>
      -- moveRight pops r off right; moveLeft pushes head back, restoring t
      TapeEquiv.refl _

/-- Moving left then right returns to a tape equivalent to the original. -/
theorem moveRight_moveLeft : ∀ t : Tape, TapeEquiv (moveRight (moveLeft t)) t
  | ⟨[], _, R⟩      =>
      -- moveLeft gives ⟨[], blank, H :: R⟩; moveRight gives ⟨[blank], H, R⟩
      ⟨rfl, ListEquiv.blank_nil, ListEquiv.refl R⟩
  | ⟨_ :: _, _, _⟩  =>
      TapeEquiv.refl _

-- ============================================================================
-- Section 6: Read/Write Properties
-- ============================================================================

/-- Reading what we just wrote returns that symbol. -/
theorem read_write (t : Tape) (s : Symbol) : read (write t s) = s := rfl

/-- Writing the symbol that's already there does nothing. -/
theorem write_read (t : Tape) : write t (read t) = t := rfl

end Tape

end PNP.TM
