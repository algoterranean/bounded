import Std
set_option autoImplicit false
namespace FuelBarrier1252

theorem fuel_enough {z h p ell : Nat} (hz : 2^h ≤ z)
    (hp : ell ≤ h*p) : 2^ell ≤ z^p := by
  calc
    2^ell ≤ 2^(h*p) := Nat.pow_le_pow_right (by decide) hp
    _ = (2^h)^p := Nat.pow_mul 2 h p
    _ ≤ z^p := Nat.pow_le_pow_left hz p

def Qno {F W Z : Type} (TermNO : F → Z → Prop) (Val : F → W → Prop)
    (f : F) (w : W) (z : Z) : Prop := TermNO f z ∧ ¬Val f w

theorem first_true_second_false {F W Z : Type}
    (TermNO : F → Z → Prop) (Val : F → W → Prop)
    (f : F) (w0 w1 : W) (z : Z)
    (hno : TermNO f z) (bad0 : ¬Val f w0) (good1 : Val f w1) :
    Qno TermNO Val f w0 z ∧ ¬Qno TermNO Val f w1 z := by
  exact ⟨⟨hno,bad0⟩,fun h => h.2 good1⟩

theorem length_only_noninterference {Z W : Type} (len : Z → Nat)
    (compute : Nat → W) (z z' : Z) (h : len z = len z') :
    compute (len z) = compute (len z') := by rw [h]

theorem append_dummy_prefix (oldFail dummy0 dummy1 : Prop)
    (h : oldFail) : dummy0 ∨ dummy1 ∨ oldFail := by
  exact Or.inr (Or.inr h)

#print axioms fuel_enough
#print axioms first_true_second_false
#print axioms length_only_noninterference
#print axioms append_dummy_prefix
end FuelBarrier1252
