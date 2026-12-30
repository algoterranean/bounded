import Std
namespace ATG.PA2572.BitRead

/-- Distinct paid finite-width residue words differ in an actual bit, even
when width is huge; no full-width comparator needed for nonuniform read. -/
theorem differing_bit {a b width : Nat}
    (ha : a<2^width) (hb : b<2^width) (hne : a≠b) :
    ∃ j<width, a.testBit j≠b.testBit j := by
  classical
  by_cases h : ∃ j<width, a.testBit j≠b.testBit j
  · exact h
  · exfalso
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j<width
    · by_cases he : a.testBit j=b.testBit j
      · exact he
      · exact False.elim (h ⟨j,hj,he⟩)
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show width≤j by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hp),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hp)]

theorem one_bit_decoder {a b width : Nat}
    (ha : a<2^width) (hb : b<2^width) (hne : a≠b) :
    ∃ j<width, ∀ x : Bool,
      ((if x then b else a).testBit j == b.testBit j)=x := by
  obtain ⟨j,hj,he⟩ := differing_bit ha hb hne
  refine ⟨j,hj,?_⟩
  intro x
  cases x with
  | false => simp [he]
  | true => simp

/-- A residue bit address needs at most logarithmic width bits; the reader
need not expand or compare the entire mod-p^eta integer. -/
theorem residue_bit_decoder {M B width : Nat}
    (hM : 0<M) (hwidth : M≤2^width)
    (hneq : (2*B)%M≠(3*B)%M) :
    ∃ j<width, ∀ x : Bool,
      (((if x then 3*B else 2*B)%M).testBit j == ((3*B)%M).testBit j)=x := by
  have ha := Nat.lt_of_lt_of_le (Nat.mod_lt (2*B) hM) hwidth
  have hb := Nat.lt_of_lt_of_le (Nat.mod_lt (3*B) hM) hwidth
  obtain ⟨j,hj,hd⟩ := one_bit_decoder ha hb hneq
  refine ⟨j,hj,?_⟩
  intro x
  cases x with
  | false => simpa using hd false
  | true => simpa using hd true
#print axioms differing_bit
#print axioms one_bit_decoder
#print axioms residue_bit_decoder
end ATG.PA2572.BitRead
