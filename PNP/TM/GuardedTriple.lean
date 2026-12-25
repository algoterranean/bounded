import PNP.TM.TripleMark

/-! A protected delimiter is three or more marks followed by a zero guard.
Other mark runs, including the empty-input tail frames, may be crossed when
the following symbol is one or blank. The four-state route records exactly
which zero is allowed to terminate the workspace scan. -/
namespace PNP.TM.GuardedTriple

open PNP.Strings

def advance (q : Fin 4) : Symbol → Option (Fin 4)
  | .mark => some ⟨min (q.val + 1) 3, by omega⟩
  | .zero => if q.val = 3 then none else some 0
  | .one | .blank => some 0

inductive Route : Fin 4 → List Symbol → Fin 4 → Prop
  | nil (q) : Route q [] q
  | step {q u r s word} : advance q s = some u → Route u word r → Route q (s :: word) r

theorem Route.append (h : Route q word r) (g : Route r tail u) : Route q (word ++ tail) u := by
  induction h with
  | nil => exact g
  | step he _ ih => exact .step he (ih g)

def embed (q : Fin 3) : Fin 4 := ⟨q.val, by omega⟩

theorem lift (h : TripleMark.Route q word r) : Route (embed q) word (embed r) := by
  induction h with
  | nil => exact .nil _
  | @clean q word r s hs h ih =>
      exact .step (by cases s <;> simp_all [advance, embed, show q.val ≠ 3 by omega]) ih
  | mark0 h ih => exact .step rfl ih
  | mark1 h ih => exact .step rfl ih

def Reset (word : List Symbol) : Prop := ∀ q, Route q word 0

theorem mark_reset (h : Reset word) : Reset (.mark :: word) := by
  intro q
  exact .step rfl (h ⟨min (q.val + 1) 3, by omega⟩)

theorem nonzero_step (s : Symbol) (hz : s ≠ .zero) (hm : s ≠ .mark) (q : Fin 4) :
    advance q s = some 0 := by cases s <;> simp_all [advance]

theorem nonzero_reset (s : Symbol) (hz : s ≠ .zero) (hm : s ≠ .mark)
    (h : Route 0 word 0) : Reset (s :: word) :=
  fun q => .step (nonzero_step s hz hm q) h

theorem replicate_reset (s : Symbol) (hz : s ≠ .zero) (hm : s ≠ .mark)
    (count : Nat) (h : Reset word) : Reset (List.replicate count s ++ word) := by
  induction count with
  | zero => exact h
  | succ count ih => exact nonzero_reset s hz hm (ih 0)

theorem replicate_route (s : Symbol) (hm : s ≠ .mark) (count : Nat) :
    Route 0 (List.replicate count s) 0 := lift (TripleMark.Route.replicate s hm count)

theorem positive_reset (s : Symbol) (hz : s ≠ .zero) (hm : s ≠ .mark)
    (count : Nat) (h : Route 0 word 0) : Reset (List.replicate (count + 1) s ++ word) :=
  nonzero_reset s hz hm ((replicate_route s hm count).append h)

theorem bits_before_reset (input : BitString) (h : Reset word) (q : Fin 4) (hq : q.val < 3) :
    Route q (input.map bitToSymbol ++ word) 0 := by
  induction input generalizing q with
  | nil => exact h q
  | cons b input ih =>
      apply Route.step (u := 0)
      · cases b <;> simp [advance, bitToSymbol, show q.val ≠ 3 by omega]
      · exact ih 0 (by decide)

theorem reversed_bits_before_reset (input : BitString) (h : Reset word) (q : Fin 4) (hq : q.val < 3) :
    Route q ((input.map bitToSymbol).reverse ++ word) 0 := by
  simpa only [List.map_reverse] using bits_before_reset input.reverse h q hq

end PNP.TM.GuardedTriple
