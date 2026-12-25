import PNP.Complexity.ForwardNP.Decode

/-!
# Forward direction — Phase 04: the marked simulation layout `layoutTape2`

`layoutTape2 nt rest` is the verifier tape realizing an ntm tape `nt` with the
unconsumed choice cells `rest` parked to the right:

```
  <codes of nt.left>  mark  code(nt.head)  <codes of nt.right>  blank blank  rest
                       ^ verifier head (the unique mark = ntm head flag)
```

The head sits on the floating `mark` just left of the current ntm cell's code;
the separator is the unique `blank`. `markedDecode`'s output is exactly the start
case `layoutTape2 (initTape input) (cert cells)` (for non-empty input), giving the
clean `decode → layout` bridge `decodeToLayout` the step gadget builds on.
-/

namespace PNP.Complexity

open PNP.Strings PNP.TM PNP.Problems

/-- The verifier tape realizing ntm tape `nt` with choice cells `rest`. -/
def layoutTape2 (nt : Tape) (rest : List Symbol) : Tape :=
  { left  := ((nt.left.reverse).flatMap code).reverse,
    head  := Symbol.mark,
    right := code nt.head ++ nt.right.flatMap code
              ++ (Symbol.blank :: Symbol.blank :: rest) }

/-- On a bitstring (symbols `zero`/`one`), `code` and `encCell` agree, so their
    flat-maps coincide. -/
theorem flatMap_code_eq_encCell_bits (l : BitString) :
    (l.map bitToSymbol).flatMap code = (l.map bitToSymbol).flatMap encCell := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      show code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code
         = encCell (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap encCell
      rw [ih]
      cases b <;> rfl

/-- **Start layout.** For non-empty input, the marked layout of the initial ntm
    config equals `markedDecode`'s output tape. -/
theorem layoutTape2_start (b : Bit) (bs cert : BitString) :
    layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)
      = ⟨[], Symbol.mark, ((b :: bs).map bitToSymbol).flatMap encCell
            ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)⟩ := by
  show layoutTape2 ⟨[], bitToSymbol b, bs.map bitToSymbol⟩ (cert.map bitToSymbol) = _
  unfold layoutTape2
  show (⟨ (([] : List Symbol).reverse.flatMap code).reverse, Symbol.mark,
          code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code
            ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol) ⟩ : Tape)
      = ⟨[], Symbol.mark, ((b :: bs).map bitToSymbol).flatMap encCell
            ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)⟩
  congr 1
  -- right lists: code(b) ++ flatMap code bs = ((b::bs).map).flatMap encCell
  show code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap code
        ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)
      = ((b :: bs).map bitToSymbol).flatMap encCell
        ++ (Symbol.blank :: Symbol.blank :: cert.map bitToSymbol)
  congr 1
  rw [flatMap_code_eq_encCell_bits bs]
  show code (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap encCell
      = encCell (bitToSymbol b) ++ (bs.map bitToSymbol).flatMap encCell
  cases b <;> rfl

/-- **Decode → layout.** `markedDecode` carries the real initial tape to the
    marked start layout (non-empty input). -/
theorem decodeToLayout (b : Bit) (bs cert : BitString) :
    RunTo markedDecode (initTape (encodeSD (b :: bs) cert))
      (layoutTape2 (initTape (b :: bs)) (cert.map bitToSymbol)) := by
  rw [layoutTape2_start]
  exact markedDecode_decodeSD (b :: bs) cert

end PNP.Complexity
