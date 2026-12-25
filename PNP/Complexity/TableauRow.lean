import PNP.Problems.OneHot
import PNP.Complexity.WindowHistory
import PNP.TM.EncodingSoundness

/-! Valid Boolean tableau rows encode exactly one finite machine configuration.
State, head and all four-symbol cell fields occupy explicit disjoint intervals.
The row constructor enumerates fields and their values, never configurations. -/
namespace PNP.Complexity.TableauRow

open PNP.TM PNP.Problems
open FiniteWindow CNF LocalConstraints Encoding

def headBase (base n : Nat) : Nat := base + n + 2
def cellBase (base n width i : Nat) : Nat := headBase base n + width + 4 * i
def endBase (base n width : Nat) : Nat := base + n + 2 + 5 * width

def constraints (base n width : Nat) : System :=
  OneHot.field base (n + 2) :: OneHot.field (headBase base n) width ::
    (List.range width).map (fun i => OneHot.field (cellBase base n width i) 4)

def Represents (σ : Assignment) (base width : Nat) (c : Config n) : Prop :=
  (cells c.tape).length = width ∧
  OneHot.Represents σ base (n + 2) (encodeMachineState c.state) ∧
  OneHot.Represents σ (headBase base n) width (position c.tape) ∧
  ∀ i : Fin width, OneHot.Represents σ (cellBase base n width i.val) 4
    (encodeSymbol (Tape.getAt (cells c.tape) i.val))

theorem state_lt (q : MachineState n) : encodeMachineState q < n + 2 := by
  cases q with
  | running q => simp only [encodeMachineState]; omega
  | halted h => cases h <;> simp [encodeMachineState]

theorem state_injective {a b : MachineState n} (h : encodeMachineState a = encodeMachineState b) : a = b := by
  have he := congrArg (decodeMachineState n) h
  simpa only [encodeMachineState_decode, Option.some.injEq] using he

theorem symbol_injective {a b : Symbol} (h : encodeSymbol a = encodeSymbol b) : a = b := by
  have he := congrArg decodeSymbol h
  simpa only [encodeSymbol_decode, Option.some.injEq] using he

theorem exists_state (n v : Nat) (h : v < n + 2) : ∃ q : MachineState n, encodeMachineState q = v := by
  by_cases hv : v < n
  · exact ⟨.running ⟨v, hv⟩, rfl⟩
  · by_cases he : v = n
    · exact ⟨.halted .accept, he.symm⟩
    · exact ⟨.halted .reject, by simp only [encodeMachineState]; omega⟩

theorem exists_symbol (v : Nat) (h : v < 4) : ∃ s : Symbol, encodeSymbol s = v := by
  have hv : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨.zero, rfl⟩
  · exact ⟨.one, rfl⟩
  · exact ⟨.blank, rfl⟩
  · exact ⟨.mark, rfl⟩

theorem constraints_eval (σ : Assignment) (base n width : Nat) :
    (constraints base n width).eval σ = true ↔
      (∃ value, OneHot.Represents σ base (n + 2) value) ∧
      (∃ value, OneHot.Represents σ (headBase base n) width value) ∧
      ∀ i, i < width → ∃ value, OneHot.Represents σ (cellBase base n width i) 4 value := by
  simp only [constraints, System.eval, List.all_cons, Bool.and_eq_true,
    OneHot.field_eval, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]

theorem Represents.valid {σ : Assignment} {base width : Nat} {c : Config n}
    (h : Represents σ base width c) : (constraints base n width).eval σ = true := by
  apply (constraints_eval σ base n width).mpr
  exact ⟨⟨_, h.2.1⟩, ⟨_, h.2.2.1⟩, fun i hi => ⟨_, h.2.2.2 ⟨i, hi⟩⟩⟩

private theorem getAt_eq_getElem (xs : List Symbol) (i : Nat) (hi : i < xs.length) :
    Tape.getAt xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons s xs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)

/-- Every satisfying row has an actual finite physical configuration. The
arbitrary assignment is decoded; no well-formedness premise is supplied. -/
theorem exists_configuration (σ : Assignment) (base n width : Nat)
    (h : (constraints base n width).eval σ = true) :
    ∃ c : Config n, Represents σ base width c := by
  obtain ⟨⟨qv, hq⟩, ⟨head, hh⟩, hcells⟩ := (constraints_eval σ base n width).mp h
  obtain ⟨q, hqv⟩ := exists_state n qv hq.1
  have hc : ∀ i : Fin width, ∃ s : Symbol,
      OneHot.Represents σ (cellBase base n width i.val) 4 (encodeSymbol s) := by
    intro i
    obtain ⟨v, hv⟩ := hcells i.val i.isLt
    obtain ⟨s, hs⟩ := exists_symbol v hv.1
    exact ⟨s, hs.symm ▸ hv⟩
  let symbols : Fin width → Symbol := fun i => Classical.choose (hc i)
  have hs : ∀ i, OneHot.Represents σ (cellBase base n width i.val) 4 (encodeSymbol (symbols i)) :=
    fun i => Classical.choose_spec (hc i)
  let xs := List.ofFn symbols
  have hxs : xs.length = width := List.length_ofFn
  have hhead : head < xs.length := by rw [hxs]; exact hh.1
  let c : Config n := ⟨q, restore xs head⟩
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact (congrArg List.length (cells_restore xs head hhead)).trans hxs
  · exact hqv.symm ▸ hq
  · change OneHot.Represents σ (headBase base n) width (position (restore xs head))
    rw [position_restore xs head hhead]
    exact hh
  · intro i
    change OneHot.Represents σ (cellBase base n width i.val) 4
      (encodeSymbol (Tape.getAt (cells (restore xs head)) i.val))
    rw [cells_restore xs head hhead, getAt_eq_getElem xs i.val (by rw [hxs]; exact i.isLt)]
    simpa only [xs, List.getElem_ofFn] using hs i

theorem constraints_iff (σ : Assignment) (base n width : Nat) :
    (constraints base n width).eval σ = true ↔ ∃ c : Config n, Represents σ base width c :=
  ⟨exists_configuration σ base n width, fun ⟨_, h⟩ => h.valid⟩

theorem Represents.unique {σ : Assignment} {base width : Nat} {a b : Config n}
    (ha : Represents σ base width a) (hb : Represents σ base width b) : a = b := by
  have hs := state_injective (OneHot.Represents.unique ha.2.1 hb.2.1)
  have hp := OneHot.Represents.unique ha.2.2.1 hb.2.2.1
  have hc : cells a.tape = cells b.tape := by
    apply List.ext_getElem (ha.1.trans hb.1.symm)
    intro i hi hj
    have hw : i < width := by rw [← ha.1]; exact hi
    have he := symbol_injective (OneHot.Represents.unique (ha.2.2.2 ⟨i, hw⟩) (hb.2.2.2 ⟨i, hw⟩))
    simpa only [getAt_eq_getElem _ i hi, getAt_eq_getElem _ i hj] using he
  have ht := FiniteWindow.injective hc hp
  cases a
  cases b
  simp only at hs ht
  cases hs
  cases ht
  rfl

theorem Represents.state_bit {σ : Assignment} {base width : Nat} {c : Config n}
    (h : Represents σ base width c) (q : MachineState n) :
    σ (base + encodeMachineState q) = true ↔ c.state = q := by
  rw [OneHot.Represents.bit h.2.1 (state_lt q)]
  exact ⟨fun he => (state_injective he).symm, fun he => by rw [he]⟩

theorem Represents.head_bit {σ : Assignment} {base width : Nat} {c : Config n}
    (h : Represents σ base width c) {i : Nat} (hi : i < width) :
    σ (headBase base n + i) = true ↔ position c.tape = i := by
  rw [OneHot.Represents.bit h.2.2.1 hi]
  exact eq_comm

theorem Represents.cell_bit {σ : Assignment} {base width : Nat} {c : Config n}
    (h : Represents σ base width c) (i : Fin width) (s : Symbol) :
    σ (cellBase base n width i.val + encodeSymbol s) = true ↔
      Tape.getAt (cells c.tape) i.val = s := by
  rw [OneHot.Represents.bit (h.2.2.2 i) (encodeSymbol_lt s)]
  exact ⟨fun he => (symbol_injective he).symm, fun he => by rw [he]⟩

theorem constraints_bounded (base n width : Nat) :
    (constraints base n width).Bounded (endBase base n width) := by
  intro c hc
  simp only [constraints, List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | rfl | ⟨i, hi, rfl⟩
  · exact Constraint.bounded_mono (OneHot.field_bounded base (n + 2)) (by
      simp only [endBase]; omega)
  · exact Constraint.bounded_mono (OneHot.field_bounded (headBase base n) width) (by
      simp only [headBase, endBase]; omega)
  · exact Constraint.bounded_mono (OneHot.field_bounded (cellBase base n width i) 4) (by
      simp only [cellBase, headBase, endBase]; omega)

theorem constraints_length (base n width : Nat) : (constraints base n width).length = width + 2 := by
  simp [constraints]

theorem constraints_alternatives (base n width : Nat) :
    alternatives (constraints base n width) = n + 2 + 5 * width := by
  have hh : ∀ xs : List Nat,
      alternatives (xs.map (fun i => OneHot.field (cellBase base n width i) 4)) = 4 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [alternatives, OneHot.field_length, ih, Nat.mul_add, Nat.add_comm]
  simp only [constraints, alternatives, OneHot.field_length, hh, List.length_range]
  omega

theorem constraints_weight (base n width : Nat) :
    systemWeight (constraints base n width) = (n + 2) * (n + 2) + width * width + 16 * width := by
  have hh : ∀ xs : List Nat,
      systemWeight (xs.map (fun i => OneHot.field (cellBase base n width i) 4)) = 16 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simp [systemWeight, OneHot.field_weight, ih, Nat.mul_add, Nat.add_comm]
  simp only [constraints, systemWeight, OneHot.field_weight, hh, List.length_range]
  omega

/-- Canonical bit at a row-local offset. Fields are decoded by their fixed
boundaries, with four bits per tape cell. Bits beyond the row are irrelevant. -/
def encode (width : Nat) (c : Config n) (offset : Nat) : Bool :=
  if offset < n + 2 then decide (offset = encodeMachineState c.state)
  else if offset < n + 2 + width then decide (offset - (n + 2) = position c.tape)
  else decide ((offset - (n + 2 + width)) % 4 =
    encodeSymbol (Tape.getAt (cells c.tape) ((offset - (n + 2 + width)) / 4)))

theorem encode_state (width : Nat) (c : Config n) (i : Nat) (hi : i < n + 2) :
    encode width c i = decide (i = encodeMachineState c.state) := by simp [encode, hi]

theorem encode_head (width : Nat) (c : Config n) (i : Nat) (hi : i < width) :
    encode width c (n + 2 + i) = decide (i = position c.tape) := by
  simp [encode, show ¬ n + 2 + i < n + 2 by omega, show n + 2 + i < n + 2 + width by omega]

theorem encode_cell (width : Nat) (c : Config n) (i j : Nat) (hj : j < 4) :
    encode width c (n + 2 + width + 4 * i + j) =
      decide (j = encodeSymbol (Tape.getAt (cells c.tape) i)) := by
  have hlow : ¬ n + 2 + width + 4 * i + j < n + 2 := by omega
  have hhigh : ¬ n + 2 + width + 4 * i + j < n + 2 + width := by omega
  have hsub : n + 2 + width + 4 * i + j - (n + 2 + width) = 4 * i + j := by omega
  simp only [encode, hlow, hhigh, ↓reduceIte, hsub]
  have hdiv : (4 * i + j) / 4 = i := by omega
  have hmod : (4 * i + j) % 4 = j := by omega
  rw [hdiv, hmod]

theorem represents_of_encoding (σ : Assignment) (base width : Nat) (c : Config n)
    (hw : (cells c.tape).length = width)
    (h : ∀ j, j < n + 2 + 5 * width → σ (base + j) = encode width c j) :
    Represents σ base width c := by
  refine ⟨hw, ⟨state_lt c.state, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    exact (h i (by omega)).trans (encode_state width c i hi)
  · rw [← hw]
    exact position_lt c.tape
  · intro i hi
    have he := (h (n + 2 + i) (by omega)).trans (encode_head width c i hi)
    simpa only [headBase, Nat.add_assoc] using he
  · intro i
    refine ⟨encodeSymbol_lt _, ?_⟩
    intro j hj
    have he := (h (n + 2 + width + 4 * i.val + j) (by omega)).trans (encode_cell width c i.val j hj)
    simpa only [cellBase, headBase, Nat.add_assoc] using he

/-- Write one canonical row into an assignment, preserving both exterior
intervals. This is assignment data, not a new machine primitive. -/
def install (σ : Assignment) (base width : Nat) (c : Config n) : Assignment := fun j =>
  if base ≤ j ∧ j < endBase base n width then encode width c (j - base) else σ j

theorem install_below (σ : Assignment) (base width : Nat) (c : Config n) {j : Nat}
    (hj : j < base) : install σ base width c j = σ j := by simp [install, show ¬ base ≤ j by omega]

theorem install_above (σ : Assignment) (base width : Nat) (c : Config n) {j : Nat}
    (hj : endBase base n width ≤ j) : install σ base width c j = σ j := by
  simp [install, show ¬ j < endBase base n width by omega]

theorem install_represents (σ : Assignment) (base width : Nat) (c : Config n)
    (hw : (cells c.tape).length = width) : Represents (install σ base width c) base width c := by
  apply represents_of_encoding _ base width c hw
  intro j hj
  simp [install, endBase, show base ≤ base + j by omega,
    show base + j < base + n + 2 + 5 * width by omega]

theorem Represents.congr {σ τ : Assignment} {base width : Nat} {c : Config n}
    (hc : Represents σ base width c)
    (h : ∀ j, j < endBase base n width → τ j = σ j) : Represents τ base width c := by
  refine ⟨hc.1, ⟨hc.2.1.1, ?_⟩, ⟨hc.2.2.1.1, ?_⟩, ?_⟩
  · intro i hi
    rw [h (base + i) (by simp only [endBase]; omega)]
    exact hc.2.1.2 i hi
  · intro i hi
    rw [h (headBase base n + i) (by simp only [headBase, endBase]; omega)]
    exact hc.2.2.1.2 i hi
  · intro i
    refine ⟨(hc.2.2.2 i).1, ?_⟩
    intro j hj
    rw [h (cellBase base n width i.val + j) (by simp only [cellBase, headBase, endBase]; omega)]
    exact (hc.2.2.2 i).2 j hj

end PNP.Complexity.TableauRow
