import PNP.Complexity.ForwardNP.MarkMove
import PNP.Complexity.ForwardNP.MarkedLayout

/-!
# Forward direction — Phase 04: drafting the step machine (navigation phases)

The monolithic per-step simulator (blueprint in `08-step-machine.md`) is built by
`seq`-composing tape-communicating sub-machines (the `TM n` model has `Fin n`
states, so values cross sub-machine boundaries via the tape, not control). This
file drafts its **navigation phases** on the marked layout, reusing the validated
library scanners:

- phase 2 (`markToSep`): from the head flag `mark` walk **right** to the separator
  `blank` — the unique blank, since codes/choices are `zero`/`one`
  (`flatMap_code_ne_blank`). Reuses `walkRightToBlank_interior_run`.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

/-- Every cell of `code σ ++ ps.flatMap code` is non-blank (codes are `zero`/`one`),
    so the separator is the first blank to the right of the head. -/
theorem code_flat_ne_blank (σ : Symbol) (ps : List Symbol) :
    ∀ s ∈ code σ ++ ps.flatMap code, s ≠ Symbol.blank := by
  intro s hs heq
  subst heq
  rw [List.mem_append] at hs
  rcases hs with hs | hs
  · exact code_ne_blank σ hs
  · exact flatMap_code_ne_blank ps hs

/-- **Step phase 2 — `markToSep`.** From the head `mark`, `walkRightToBlank`
    scans the head code and the right codes and halts on the separator `blank`,
    the choice region (`blank :: rest`) intact. -/
theorem markToSep_run (L rest : List Symbol) (σ : Symbol) (ps : List Symbol) :
    RunTo walkRightToBlank
      ⟨L, Symbol.mark, code σ ++ ps.flatMap code ++ (Symbol.blank :: Symbol.blank :: rest)⟩
      ⟨(code σ ++ ps.flatMap code).reverse ++ Symbol.mark :: L, Symbol.blank,
        Symbol.blank :: rest⟩ :=
  walkRightToBlank_interior_run L (code σ ++ ps.flatMap code) (Symbol.blank :: rest)
    Symbol.mark (by decide) (code_flat_ne_blank σ ps)

/-- Every cell of `ps.flatMap code` is non-`mark` (codes are `zero`/`one`), so the
    head flag is the first mark to the left when returning from the choices. -/
theorem flat_code_ne_mark (ps : List Symbol) :
    ∀ s ∈ ps.flatMap code, s ≠ Symbol.mark := by
  intro s hs heq; subst heq; exact flatMap_code_ne_mark ps hs

/-- **Step phase 5 — `homeToMark`.** Walk **left** back to the head flag `mark`.
    Works from anywhere whose leftward path to the mark is mark-free (choice cells
    and codes are `zero`/`one`, separator cells are `blank`). A `RunTo` wrapper over
    the library `walkLeftToMark_runBounded`. -/
theorem homeToMark_run (pre rest right : List Symbol) (h : Symbol)
    (hh : h ≠ Symbol.mark) (hpre : ∀ s ∈ pre, s ≠ Symbol.mark) :
    RunTo walkLeftToMark ⟨pre ++ Symbol.mark :: rest, h, right⟩
      ⟨rest, Symbol.mark, pre.reverse ++ h :: right⟩ :=
  runBounded_to_run (walkLeftToMark_runBounded pre right h rest hh hpre (Nat.le_refl _))

-- ============================================================================
-- Apply phase: move the head flag past a full code (two cells)
-- ============================================================================

/-- Move the head `mark` one *code* (two cells) to the right. -/
def moveMarkRightCode := seq swapMarkRight swapMarkRight

/-- `moveMarkRightCode` carries the `mark` past a 2-cell code `[a,b]`. -/
theorem moveMarkRightCode_run (L rest : List Symbol) (a b : Symbol) :
    RunTo moveMarkRightCode ⟨L, Symbol.mark, a :: b :: rest⟩ ⟨b :: a :: L, Symbol.mark, rest⟩ :=
  RunTo.seq (swapMarkRight_run L (b :: rest) a) (swapMarkRight_run (a :: L) rest b)

/-- Move the head `mark` one *code* (two cells) to the left. -/
def moveMarkLeftCode := seq swapMarkLeft swapMarkLeft

/-- `moveMarkLeftCode` carries the `mark` past a 2-cell code `[a,b]` on its left. -/
theorem moveMarkLeftCode_run (L rest : List Symbol) (a b : Symbol) :
    RunTo moveMarkLeftCode ⟨a :: b :: L, Symbol.mark, rest⟩ ⟨L, Symbol.mark, b :: a :: rest⟩ :=
  RunTo.seq (swapMarkLeft_run (b :: L) rest a) (swapMarkLeft_run L (a :: rest) b)

-- ============================================================================
-- Apply phase: overwrite the head cell's code with `[x, y]`
-- ============================================================================

/-- Overwrite the two cells right of the head `mark` with `x, y`, returning the
    head to the `mark`. -/
def writePairAtHead (x y : Symbol) :=
  seq moveRightOnce (seq (writeAndHalt x Direction.right)
    (seq (writeAndHalt y Direction.left) moveLeftOnce))

/-- `writePairAtHead x y` replaces the head cell's code `[c0,c1]` with `[x,y]`. -/
theorem writePairAtHead_run (L rest : List Symbol) (x y c0 c1 : Symbol) :
    RunTo (writePairAtHead x y) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, x :: y :: rest⟩ := by
  have m1 : RunTo moveRightOnce ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨Symbol.mark :: L, c0, c1 :: rest⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce _)
  have w1 : RunTo (writeAndHalt x Direction.right) ⟨Symbol.mark :: L, c0, c1 :: rest⟩
      ⟨x :: Symbol.mark :: L, c1, rest⟩ :=
    RunTo.ofStep _ (step_writeAndHalt x Direction.right _)
  have w2 : RunTo (writeAndHalt y Direction.left) ⟨x :: Symbol.mark :: L, c1, rest⟩
      ⟨Symbol.mark :: L, x, y :: rest⟩ :=
    RunTo.ofStep _ (step_writeAndHalt y Direction.left _)
  have m2 : RunTo moveLeftOnce ⟨Symbol.mark :: L, x, y :: rest⟩
      ⟨L, Symbol.mark, x :: y :: rest⟩ :=
    RunTo.ofStep moveLeftOnce (step_moveLeftOnce _)
  exact RunTo.seq m1 (RunTo.seq w1 (RunTo.seq w2 m2))

-- ============================================================================
-- Apply a resolved transition: write `code(w)` at the head and move the mark
-- ============================================================================

/-- The 2-bit code of a symbol, as a pair (the two cells of `code`). -/
def code2 : Symbol → Symbol × Symbol
  | Symbol.zero  => (Symbol.zero, Symbol.zero)
  | Symbol.one   => (Symbol.one,  Symbol.one)
  | Symbol.blank => (Symbol.zero, Symbol.one)
  | Symbol.mark  => (Symbol.one,  Symbol.zero)

theorem code_eq_code2 (s : Symbol) : code s = [(code2 s).1, (code2 s).2] := by
  cases s <;> rfl

/-- Apply phase, head-move **right**: write `code(w)` at the head and move the mark
    one code right (the new ntm head is the next cell). -/
def applyAtRight (w : Symbol) :=
  seq (writePairAtHead (code2 w).1 (code2 w).2) moveMarkRightCode

theorem applyAtRight_run (L rest : List Symbol) (w c0 c1 : Symbol) :
    RunTo (applyAtRight w) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨(code2 w).2 :: (code2 w).1 :: L, Symbol.mark, rest⟩ :=
  RunTo.seq (writePairAtHead_run L rest (code2 w).1 (code2 w).2 c0 c1)
    (moveMarkRightCode_run L rest (code2 w).1 (code2 w).2)

/-- Apply phase, head-move **left**. -/
def applyAtLeft (w : Symbol) :=
  seq (writePairAtHead (code2 w).1 (code2 w).2) moveMarkLeftCode

theorem applyAtLeft_run (L rest : List Symbol) (w a b c0 c1 : Symbol) :
    RunTo (applyAtLeft w) ⟨a :: b :: L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, b :: a :: (code2 w).1 :: (code2 w).2 :: rest⟩ :=
  RunTo.seq (writePairAtHead_run (a :: b :: L) rest (code2 w).1 (code2 w).2 c0 c1)
    (moveMarkLeftCode_run L ((code2 w).1 :: (code2 w).2 :: rest) a b)

/-- Apply phase, head **stays**: just rewrite the head cell's code. -/
def applyAtStay (w : Symbol) := writePairAtHead (code2 w).1 (code2 w).2

theorem applyAtStay_run (L rest : List Symbol) (w c0 c1 : Symbol) :
    RunTo (applyAtStay w) ⟨L, Symbol.mark, c0 :: c1 :: rest⟩
      ⟨L, Symbol.mark, (code2 w).1 :: (code2 w).2 :: rest⟩ :=
  writePairAtHead_run L rest (code2 w).1 (code2 w).2 c0 c1

end PNP.Complexity
