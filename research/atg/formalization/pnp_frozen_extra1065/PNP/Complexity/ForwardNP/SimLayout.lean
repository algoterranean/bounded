import PNP.Complexity.ForwardNP.CertFormat
import PNP.Complexity.NTMCombinators

/-!
# Forward direction — Phase 03: single-tape simulation layout & decode gadget

The verifier simulates `ntm` on one tape, keeping the unconsumed choice sequence
parked to the right behind a separator. We use a **homogeneous 2-cell code** for
the simulated symbols so the verifier's structural separator is unambiguous even
though `ntm` shares the alphabet `{zero, one, blank, mark}` (resolves the
`mark`-collision risk of `00_PLAN §3 / 03 note 5`):

- each simulated symbol `σ` is stored as the pair `[σ, σ]` (homogeneous);
- the **separator** is the *inhomogeneous* pair `sepPair = [zero, one]`, which is
  never a data pair, so it is found unambiguously by scanning right.

The crucial payoff: `dbl input` (Phase 01) is *already* the 2-cell encoding of
`input`, and the terminator `[false, true]` of `encodeSD` is *already* the
separator. Hence `initTape (encodeSD input cert)` **is** the simulation start
layout — the decode gadget `decodeSD` does no transformation (the head is already
at position 0 of the simulated region). Materialising fresh blank cells when the
head reaches the separator is handled by the step gadget (Phase 04).

Depends on Phases 01–02.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

-- ============================================================================
-- Section 1: The 2-cell symbol code
-- ============================================================================

/-- A simulated symbol `σ` is stored as the homogeneous pair `[σ, σ]`. -/
def encCell (s : Symbol) : List Symbol := [s, s]

/-- The structural separator between the simulated region and the choice region:
    the unique *inhomogeneous* pair, never produced by `encCell`. -/
def sepPair : List Symbol := [Symbol.zero, Symbol.one]

/-- `encCell` always produces a homogeneous pair; in particular it is never the
    separator. -/
theorem encCell_ne_sepPair (s : Symbol) : encCell s ≠ sepPair := by
  cases s <;> simp [encCell, sepPair]

/-- Doubling a bitstring and reading it as symbols is exactly the 2-cell encoding
    of the bitstring read as symbols. -/
theorem dbl_map_bitToSymbol (l : BitString) :
    (dbl l).map bitToSymbol = (l.map bitToSymbol).flatMap encCell := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      show bitToSymbol b :: bitToSymbol b :: (dbl bs).map bitToSymbol
         = (bitToSymbol b :: bs.map bitToSymbol).flatMap encCell
      rw [List.flatMap_cons]
      show bitToSymbol b :: bitToSymbol b :: (dbl bs).map bitToSymbol
         = encCell (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap encCell
      rw [ih]; rfl

-- ============================================================================
-- Section 2: The simulation layout
-- ============================================================================

/-- An abstract description of the verifier's tape during simulation: the
    simulated `ntm` tape (a zipper) plus the raw, still-unconsumed choice-region
    cells parked to the right. The `ntm` running state lives in finite control
    (Phase 04), not here. -/
structure SimLayout where
  ntm  : Tape          -- the simulated ntm tape
  rest : List Symbol   -- raw choice-region cells (the unconsumed certificate)

/-- The concrete verifier tape realizing a `SimLayout`. The head sits on the
    first cell of the current ntm cell's pair; to its right are: the second cell
    of that pair, the 2-cell encoding of the ntm tape's right part, the
    separator, and the choice region. -/
def layoutTape (L : SimLayout) : Tape :=
  ⟨ L.ntm.left.flatMap encCell,
    L.ntm.head,
    L.ntm.head :: (L.ntm.right.flatMap encCell ++ sepPair ++ L.rest) ⟩

/-- The simulation **start layout** for `input`/`cert`. -/
def startLayout (input cert : BitString) : SimLayout :=
  { ntm := initTape input, rest := cert.map bitToSymbol }

/-- **The encoding already lays the start layout.** For a non-empty input, the
    raw tape `initTape (encodeSD input cert)` equals the start layout's verifier
    tape — no decoding work is needed. (For an empty input the head starts on the
    separator, the degenerate "ntm head on a fresh blank" case the step gadget
    materialises in Phase 04.) -/
theorem layoutTape_start (b : Bit) (bs cert : BitString) :
    layoutTape (startLayout (b :: bs) cert) = initTape (encodeSD (b :: bs) cert) := by
  show (⟨ (initTape (b :: bs)).left.flatMap encCell,
          (initTape (b :: bs)).head,
          (initTape (b :: bs)).head ::
            ((initTape (b :: bs)).right.flatMap encCell ++ sepPair ++ cert.map bitToSymbol) ⟩
        : Tape)
      = initTape (encodeSD (b :: bs) cert)
  -- initTape (b :: bs) = ⟨[], bitToSymbol b, bs.map bitToSymbol⟩
  show (⟨ ([] : List Symbol).flatMap encCell,
          bitToSymbol b,
          bitToSymbol b ::
            ((bs.map bitToSymbol).flatMap encCell ++ sepPair ++ cert.map bitToSymbol) ⟩
        : Tape)
      = initTape (encodeSD (b :: bs) cert)
  -- encodeSD (b::bs) cert = b :: b :: (dbl bs ++ [false,true] ++ cert)
  have henc : encodeSD (b :: bs) cert
      = b :: b :: (dbl bs ++ (false :: true :: cert)) := rfl
  rw [henc]
  show _ = initTape (b :: b :: (dbl bs ++ (false :: true :: cert)))
  -- initTape (b :: rest) = ⟨[], bitToSymbol b, rest.map bitToSymbol⟩
  show (⟨ ([] : List Symbol).flatMap encCell,
          bitToSymbol b,
          bitToSymbol b ::
            ((bs.map bitToSymbol).flatMap encCell ++ sepPair ++ cert.map bitToSymbol) ⟩
        : Tape)
      = ⟨ [], bitToSymbol b,
          (b :: (dbl bs ++ (false :: true :: cert))).map bitToSymbol ⟩
  rw [List.flatMap_nil]
  congr 1
  -- the right lists agree
  show bitToSymbol b ::
        ((bs.map bitToSymbol).flatMap encCell ++ sepPair ++ cert.map bitToSymbol)
      = bitToSymbol b ::
          ((dbl bs ++ (false :: true :: cert)).map bitToSymbol)
  congr 1
  rw [List.map_append, ← dbl_map_bitToSymbol]
  show (dbl bs).map bitToSymbol ++ sepPair ++ cert.map bitToSymbol
      = (dbl bs).map bitToSymbol ++ (false :: true :: cert).map bitToSymbol
  rw [List.append_assoc]
  congr 1

-- ============================================================================
-- Section 3: The decode gadget (trivial: the encoding is already the layout)
-- ============================================================================

/-- The decode gadget: a one-step machine that halt-accepts leaving the tape
    unchanged (it writes back the symbol it reads). Because `encodeSD` already
    lays the simulation tape (`layoutTape_start`), `decodeSD` performs no
    transformation; it exists only to occupy the "front end" slot of
    `verifierFor = seq decodeSD driver` (Phase 05). -/
def decodeSD : TM 1 where
  start := ⟨0, by omega⟩
  transition := fun _ s =>
    { nextState := MachineState.halted HaltState.accept, write := s, move := Direction.stay }

/-- One step of `decodeSD` halt-accepts without changing the tape. -/
theorem step_decodeSD (t : Tape) :
    step decodeSD { state := MachineState.running decodeSD.start, tape := t }
      = { state := MachineState.halted HaltState.accept, tape := t } := by
  show ({ state := MachineState.halted HaltState.accept, tape := t.write t.read } : Config 1)
      = { state := MachineState.halted HaltState.accept, tape := t }
  congr 1

/-- `decodeSD` reaches the layout (= the raw encoded tape) in one step. -/
theorem decodeSD_run (input cert : BitString) :
    RunTo decodeSD (initTape (encodeSD input cert)) (initTape (encodeSD input cert)) :=
  RunTo.ofStep decodeSD (step_decodeSD _)

/-- Step bound for `decodeSD`: a single step (linear, in fact constant). -/
theorem decodeSD_runBounded (input cert : BitString) :
    RunBounded decodeSD (initTape (encodeSD input cert)) (initTape (encodeSD input cert)) 1 :=
  runBounded_of_step decodeSD _ _ 1 (step_decodeSD _) (Nat.le_refl 1)

end PNP.Complexity
