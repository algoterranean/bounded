import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

namespace GateTruth2615

theorem and_gate (x y z : Bool) :
    ((!z || x) && (!z || y) && (z || !x || !y)) = true ↔ z = (x && y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem or_gate (x y z : Bool) :
    ((z || !x) && (z || !y) && (!z || x || y)) = true ↔ z = (x || y) := by
  cases x <;> cases y <;> cases z <;> decide

theorem not_gate (x z : Bool) :
    ((!z || !x) && (z || x)) = true ↔ z = !x := by
  cases x <;> cases z <;> decide

theorem copy_gate (x z : Bool) :
    ((!z || x) && (z || !x)) = true ↔ z = x := by
  cases x <;> cases z <;> decide

/-- A deterministic auxiliary extension preserves exact witness count.
No ambient truth oracle is used by the extension map. -/
def extensionEquiv {W A : Type} (valid : W → Prop) (cert : W×A → Prop)
    (ext : W → A)
    (exact_cert : ∀ w a, cert (w,a) ↔ valid w ∧ a=ext w) :
    {x : W×A // cert x} ≃ {w : W // valid w} where
  toFun := fun x => ⟨x.val.1, ((exact_cert x.val.1 x.val.2).mp x.property).1⟩
  invFun := fun w => ⟨(w.val,ext w.val),(exact_cert w.val (ext w.val)).mpr ⟨w.property,rfl⟩⟩
  left_inv := by
    intro x
    apply Subtype.ext
    exact Prod.ext rfl (((exact_cert x.val.1 x.val.2).mp x.property).2.symm)
  right_inv := by intro x; rfl

theorem extension_count {W A : Type} (valid : W → Prop) (cert : W×A → Prop)
    (ext : W → A)
    (exact_cert : ∀ w a, cert (w,a) ↔ valid w ∧ a=ext w)
    [Fintype {x : W×A // cert x}] [Fintype {w : W // valid w}] :
    Fintype.card {x : W×A // cert x} = Fintype.card {w : W // valid w} :=
  Fintype.card_congr (extensionEquiv valid cert ext exact_cert)

def bitVal (b : Bool) : Int := if b then 1 else 0

/-- Clause indicator over a Boolean tuple is the genuine 0/1 OR,
not an off-Boolean numerical surrogate. -/
theorem clause3 (a b c : Bool) :
    1 - (1-bitVal a)*(1-bitVal b)*(1-bitVal c) = bitVal (a || b || c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Recode the allowed fixed prefix values 1 and 2 to Boolean
inputs for the universal polynomial in a large odd prime field. -/
theorem prefix_recode (v : Bool) :
    ((bitVal v+1)-1) = bitVal v := by omega

#print axioms and_gate
#print axioms or_gate
#print axioms not_gate
#print axioms copy_gate
#print axioms extension_count
#print axioms clause3
#print axioms prefix_recode
end GateTruth2615
