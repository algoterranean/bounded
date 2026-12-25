import PNP.Complexity.ForwardNP.MarkedCode
import PNP.Complexity.ForwardNP.Shuttle

/-!
# Forward direction — Phase 04: the marked-tape decode gadget `markedDecode`

`markedDecode` transforms `initTape (encodeSD input cert)` into the marked
simulation layout

```
mark · code(input) · blank · blank · cert
 ^head
```

where the `mark` (head flag) and the first `blank` (separator) are the *unique*
cells of their kind (see `MarkedCode.lean`). It is an 8-stage pipeline assembled
by `RunTo.seq`:

1. `moveLeftOnce`         — step onto a fresh blank at the (infinite) left
2. `writeAndHalt mark`    — write the head flag there (no shift needed)
3. `moveRightOnce`        — back onto `code(input)[0]`, with `mark` parked left
4. `walkRightToSep`       — scan the homogeneous input codes to the `[zero,one]`
                            terminator (reused from `Shuttle.lean`)
5. `writeAndHalt blank`   — overwrite the terminator's `one` with `blank`
6. `moveLeftOnce`         — onto the terminator's `zero`
7. `writeAndHalt blank`   — overwrite it with `blank` (separator = two blanks)
8. `walkLeftToMark`       — return to the head flag

Input codes are `encCell`-homogeneous because the input is `zero`/`one`
(`code = encCell` there), so stage 4 is exactly `walkRightToSep`'s setting.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

/-- The marked-tape decode gadget (8-stage pipeline). -/
def markedDecode :=
  seq moveLeftOnce
 (seq (writeAndHalt Symbol.mark Direction.stay)
 (seq moveRightOnce
 (seq walkRightToSep
 (seq (writeAndHalt Symbol.blank Direction.stay)
 (seq moveLeftOnce
 (seq (writeAndHalt Symbol.blank Direction.stay)
      walkLeftToMark))))))

/-- `markedDecode` reaches the marked start layout: head on the unique `mark`,
    the input codes intact, the `[zero,one]` terminator rewritten to two blanks
    (the unique-`blank` separator), and the certificate parked to the right. -/
theorem markedDecode_run (psym CC : List Symbol) (h0 : Symbol) (R0 : List Symbol)
    (hnm : ∀ c ∈ psym.flatMap encCell, c ≠ Symbol.mark)
    (hcells : h0 :: R0 = psym.flatMap encCell ++ sepPair ++ CC) :
    RunTo markedDecode ⟨[], h0, R0⟩
      ⟨[], Symbol.mark,
       psym.flatMap encCell ++ (Symbol.blank :: Symbol.blank :: CC)⟩ := by
  have h_h : Symbol.blank ≠ Symbol.mark := by decide
  have h_pre : ∀ s ∈ (psym.flatMap encCell).reverse, s ≠ Symbol.mark :=
    fun s hs => hnm s (List.mem_reverse.mp hs)
  -- Stage runs with explicit intermediate tapes
  have hA : RunTo moveLeftOnce ⟨[], h0, R0⟩ ⟨[], Symbol.blank, h0 :: R0⟩ :=
    RunTo.ofStep moveLeftOnce (step_moveLeftOnce _)
  have hB : RunTo (writeAndHalt Symbol.mark Direction.stay)
      ⟨[], Symbol.blank, h0 :: R0⟩ ⟨[], Symbol.mark, h0 :: R0⟩ :=
    RunTo.ofStep _ (step_writeAndHalt Symbol.mark Direction.stay _)
  have hC : RunTo moveRightOnce ⟨[], Symbol.mark, h0 :: R0⟩ ⟨[Symbol.mark], h0, R0⟩ :=
    RunTo.ofStep moveRightOnce (step_moveRightOnce _)
  have hD : RunTo walkRightToSep ⟨[Symbol.mark], h0, R0⟩
      ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.one, CC⟩ :=
    walkRightToSep_run psym [Symbol.mark] CC h0 R0 hcells
  have hE : RunTo (writeAndHalt Symbol.blank Direction.stay)
      ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.one, CC⟩
      ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, CC⟩ :=
    RunTo.ofStep _ (step_writeAndHalt Symbol.blank Direction.stay _)
  have hF : RunTo moveLeftOnce
      ⟨Symbol.zero :: (psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, CC⟩
      ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.zero, Symbol.blank :: CC⟩ :=
    RunTo.ofStep moveLeftOnce (step_moveLeftOnce _)
  have hG : RunTo (writeAndHalt Symbol.blank Direction.stay)
      ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.zero, Symbol.blank :: CC⟩
      ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank :: CC⟩ :=
    RunTo.ofStep _ (step_writeAndHalt Symbol.blank Direction.stay _)
  have hH : RunTo walkLeftToMark
      ⟨(psym.flatMap encCell).reverse ++ [Symbol.mark], Symbol.blank, Symbol.blank :: CC⟩
      ⟨[], Symbol.mark, psym.flatMap encCell ++ (Symbol.blank :: Symbol.blank :: CC)⟩ := by
    have h := runBounded_to_run
      (walkLeftToMark_runBounded (psym.flatMap encCell).reverse (Symbol.blank :: CC)
        Symbol.blank [] h_h h_pre (Nat.le_refl _))
    -- output: ⟨[], mark, ((flatMap).reverse).reverse ++ blank :: blank :: CC⟩
    rw [List.reverse_reverse] at h
    exact h
  exact RunTo.seq hA (RunTo.seq hB (RunTo.seq hC (RunTo.seq hD
    (RunTo.seq hE (RunTo.seq hF (RunTo.seq hG hH))))))

-- ============================================================================
-- Connection to the actual initial tape `initTape (encodeSD input cert)`
-- ============================================================================

/-- Members of `ps.flatMap encCell` are members of `ps` (since `encCell σ = [σ,σ]`). -/
theorem mem_flatMap_encCell {ps : List Symbol} {c : Symbol}
    (h : c ∈ ps.flatMap encCell) : c ∈ ps := by
  induction ps with
  | nil => simp at h
  | cons σ ps ih =>
      rw [List.flatMap_cons, List.mem_append] at h
      rcases h with h | h
      · simp only [encCell, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem σ (ih h)

/-- The cells of `initTape (encodeSD input cert)`, read as symbols: the input's
    homogeneous codes, the `[zero,one]` separator pattern, then the certificate. -/
theorem encodeSD_cells (input cert : BitString) :
    (encodeSD input cert).map bitToSymbol
      = (input.map bitToSymbol).flatMap encCell ++ sepPair ++ cert.map bitToSymbol := by
  unfold encodeSD
  rw [List.map_append, dbl_map_bitToSymbol]
  show (input.map bitToSymbol).flatMap encCell ++ (false :: true :: cert).map bitToSymbol
     = (input.map bitToSymbol).flatMap encCell ++ sepPair ++ cert.map bitToSymbol
  rw [List.append_assoc]; rfl

/-- **`markedDecode` decodes the real initial tape.** From
    `initTape (encodeSD input cert)` it reaches the marked start layout. -/
theorem markedDecode_decodeSD (input cert : BitString) :
    RunTo markedDecode (initTape (encodeSD input cert))
      ⟨[], Symbol.mark, (input.map bitToSymbol).flatMap encCell
            ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)⟩ := by
  obtain ⟨b', r', hbr⟩ : ∃ b' r', encodeSD input cert = b' :: r' := by
    unfold encodeSD
    cases h : dbl input with
    | nil => exact ⟨false, true :: cert, by simp⟩
    | cons x xs => exact ⟨x, xs ++ false :: true :: cert, by simp⟩
  rw [hbr]
  show RunTo markedDecode ⟨[], bitToSymbol b', r'.map bitToSymbol⟩ _
  apply markedDecode_run (input.map bitToSymbol) (cert.map bitToSymbol)
    (bitToSymbol b') (r'.map bitToSymbol)
  · intro c hc
    obtain ⟨b, _, hb⟩ := List.mem_map.mp (mem_flatMap_encCell hc)
    rw [← hb]; cases b <;> decide
  · rw [show bitToSymbol b' :: r'.map bitToSymbol = (b' :: r').map bitToSymbol from rfl,
        ← hbr, encodeSD_cells]

end PNP.Complexity
