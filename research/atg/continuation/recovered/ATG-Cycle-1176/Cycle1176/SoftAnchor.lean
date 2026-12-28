import Std
set_option autoImplicit false
namespace Cycle1176

-- Coordinatewise F2 masks represent an actual matrix × vector product;
-- only cancellation is needed for witness transfer.
theorem unmask_bit (z h : Bool) :
    Bool.xor (Bool.xor z h) h = z := by
  cases z <;> cases h <;> decide

def Mask (q : Nat) := Fin q → Bool

def xorVec {q : Nat} (a b : Mask q) : Mask q :=
  fun j => Bool.xor (a j) (b j)

theorem unmask {q : Nat} (z h : Mask q) :
    xorVec (xorVec z h) h = z := by
  funext j
  exact unmask_bit (z j) (h j)

-- Injective public challenge maps force every valid preimage to be the
-- planted preimage, not merely some preimage.
theorem any_preimage_recovers {X : Type} {q : Nat}
    (f : X → X) (inj : ∀ a b, f a = f b → a = b)
    (hash : X → Mask q) (a w : X) (z : Mask q)
    (hw : f w = f a) :
    xorVec (xorVec z (hash a)) (hash w) = z := by
  rw [inj w a hw]
  exact unmask z (hash a)

-- A single indexed reduction, including variable indices, not a finite
-- collection of unrelated reductions.
theorem indexed_transfer {I X Y : Type} {q : Nat}
    (f : I → X → Y)
    (inj : ∀ i a b, f i a = f i b → a = b)
    (hash : I → X → Mask q) (secret : Mask q)
    (a : I → X) (i : I) (w : X) (hw : f i w = f i (a i)) :
    xorVec (xorVec secret (hash i (a i))) (hash i w) = secret := by
  rw [inj i w (a i) hw]
  exact unmask secret (hash i (a i))

-- Guarded disjunctions are covered by the same variable-slot converter.
theorem guarded_selector {I X Y : Type} {q : Nat}
    (f : I → X → Y)
    (inj : ∀ i a b, f i a = f i b → a = b)
    (hash : I → X → Mask q) (secret : Mask q)
    (a : I → X) (g : I → Prop)
    (h : ∃ i w, g i ∧ f i w = f i (a i)) :
    ∃ i w, g i ∧ xorVec (xorVec secret (hash i (a i))) (hash i w) = secret := by
  obtain ⟨i,w,hg,hw⟩ := h
  exact ⟨i,w,hg,indexed_transfer f inj hash secret a i w hw⟩

inductive Pos (I : Type) where
  | leaf : I → Pos I
  | and : Pos I → Pos I → Pos I
  | or : Pos I → Pos I → Pos I

def Holds {I : Type} (p : I → Prop) : Pos I → Prop
  | .leaf i => p i
  | .and a b => Holds p a ∧ Holds p b
  | .or a b => Holds p a ∨ Holds p b

theorem positive_extract {I : Type} (p : I → Prop) (t : Pos I)
    (h : Holds p t) : ∃ i, p i := by
  induction t with
  | leaf i => exact ⟨i,h⟩
  | and a b ha hb => exact ha h.1
  | or a b ha hb =>
    rcases h with h | h
    · exact ha h
    · exact hb h

theorem no_positive_family {I W A : Type} (B : I → W → Prop)
    (VA : A → Prop) (R : I → W → A)
    (maps : ∀ i w, B i w → VA (R i w))
    (negative : ∀ a, ¬ VA a) : ∀ i w, ¬ B i w := by
  intro i w hb
  exact negative (R i w) (maps i w hb)

#print axioms unmask_bit
#print axioms unmask
#print axioms any_preimage_recovers
#print axioms indexed_transfer
#print axioms guarded_selector
#print axioms positive_extract
#print axioms no_positive_family
end Cycle1176
