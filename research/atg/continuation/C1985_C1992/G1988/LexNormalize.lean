import Std
namespace G1988
theorem unitGadget (x a : Bool)
    (h1 : x || a = true) (h2 : x || !a = true)
    (h3 : !x || a = true) : x = true ∧ a = true := by
  cases x <;> cases a <;> simp_all
theorem balanceGadget (x y : Bool) (h1 : x || y = true)
    (h2 : !x || !y = true) : y = !x := by
  cases x <;> cases y <;> simp_all
theorem selectorBarrier {W : Type} (val : W → Prop)
    (guard : Bool → W → Prop) (same : ∀ w, guard false w ↔ val w)
    (w : W) (minTrue : ∀ z, ¬ guard false z) : ¬val w :=
  fun h => minTrue w ((same w).mpr h)
theorem exactMinimum {W Z : Type} (val : W → Prop) (valid : Z → Prop)
    (cost : W → Nat) (costZ : Z → Nat)
    (lift : W → Z) (project : Z → W)
    (forward : ∀ w, val w → valid (lift w) ∧ costZ (lift w) = cost w)
    (back : ∀ z, valid z → val (project z) ∧ cost (project z) = costZ z)
    (z : Z) (hz : valid z) (minimum : ∀ z', valid z' → costZ z ≤ costZ z') :
    val (project z) ∧ ∀ w, val w → cost (project z) ≤ cost w := by
  refine ⟨(back z hz).1,?_⟩
  intro w hw
  rw [(back z hz).2,← (forward w hw).2]
  exact minimum (lift w) (forward w hw).1
theorem strictTransport {W Z : Type} (val : W → Prop) (valid : Z → Prop)
    (c : W → Nat) (d : Z → Nat) (lift : W → Z)
    (h : ∀ w, val w → valid (lift w) ∧ d (lift w) = c w)
    (w w' : W) (hw : val w) (hw' : val w') (lt : c w < c w') :
    valid (lift w) ∧ d (lift w) < d (lift w') := by
  refine ⟨(h w hw).1,?_⟩
  rw [(h w hw).2,(h w' hw').2]
  exact lt
#print axioms unitGadget
#print axioms balanceGadget
#print axioms selectorBarrier
#print axioms exactMinimum
#print axioms strictTransport
end G1988
