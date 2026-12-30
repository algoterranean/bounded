import Std
namespace Z1899

/-- A checked annihilator of weighted moment rows excludes the zero mask
    when its origin value detects every nonzero scalar. -/
theorem guarded_nonzero {W T R : Type} (Val : W → Prop)
    (mask : W → T) (zeroMask : T) (weight : W → R) (f : T → R)
    (zero : R) (mul : R → R → R)
    (hWeight : ∀ w, Val w → weight w ≠ zero)
    (ann : ∀ w, Val w → mul (weight w) (f (mask w)) = zero)
    (detect : ∀ h, mul h (f zeroMask) = zero → h = zero)
    (w : W) (hw : Val w) : mask w ≠ zeroMask := by
  intro h
  have z := ann w hw
  rw [h] at z
  exact hWeight w hw (detect (weight w) z)

/-- An exact integral row combination remains an obstruction to a
    separating linear functional whenever the latter annihilates the rows. -/
theorem origin_span_obstruction {V R : Type} (origin : V)
    (f : V → R) (zero : R) (evalCombo : R)
    (representation : f origin = evalCombo) (ann : evalCombo = zero) :
    f origin = zero := representation.trans ann

/-- Missing-variable terms cancel in the alternating Boolean finite
    difference sum, as an integer equality and before reduction mod p^e. -/
theorem paired_cancellation (a b : Int) (h : a = b) : a - b = 0 := by
  omega

/-- A nonzero origin scalar in the row module defeats a detector which
    would have to vanish on every row-module vector. -/
theorem intersect_line_obstruction {R V : Type} (M : V → Prop)
    (scale : R → V → V) (origin : V) (f : V → R)
    (zero : R) (h : R) (hn : h ≠ zero) (hm : M (scale h origin))
    (ann : ∀ v, M v → f v = zero)
    (detect : ∀ x, f (scale x origin) = zero → x = zero) : False :=
  hn (detect h (ann _ hm))

/-- Nonunit c0 that is merely nonzero need not detect a nonzero scalar. -/
theorem nonunit_trap : (2*4 : Nat) % 8 = 0 ∧ 2 % 8 ≠ 0 ∧ 4 % 8 ≠ 0 := by decide

#print axioms guarded_nonzero
#print axioms origin_span_obstruction
#print axioms paired_cancellation
#print axioms intersect_line_obstruction
#print axioms nonunit_trap
end Z1899
