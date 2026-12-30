import Std
namespace Z1915

/-- Complementing the raw variable and every occurrence polarity by the
    same Boolean switch preserves literal satisfaction exactly. -/
theorem switch_literal (x s t : Bool) :
    Bool.xor x t = Bool.xor s t ↔ x = s := by
  cases x <;> cases s <;> cases t <;> decide

/-- Relative occurrence signs are invariant under the variable switch. -/
theorem relative_sign (s first t : Bool) :
    Bool.xor (Bool.xor s t) (Bool.xor first t) = Bool.xor s first := by
  cases s <;> cases first <;> cases t <;> decide

/-- Canonical-to-alias-to-canonical witness switching is an involution. -/
theorem inverse_switch (x t : Bool) :
    Bool.xor (Bool.xor x t) t = x := by cases x <;> cases t <;> decide

/-- If recipe and neutral pad contributions agree in normalized-key
    coordinates, the composed patch contributes zero relative change. -/
theorem neutral_pad (r z : Nat) (h : r = z) : r ^^^ z = 0 := by
  rw [h,Nat.xor_self]

/-- Any old canonical witness remains a genuine candidate for the new
    raw alias once the normalized key is the same. The actual codec
    transport, not equality of witness bytes, justifies the lift. -/
theorem core_alias_lift {F W : Type} (Val : F → W → Prop)
    (norm : F → F) (lift : F → W → W)
    (hl : ∀ f w, Val (norm f) w → Val f (lift f w))
    (f g : F) (w : W) (hk : norm f = norm g)
    (hw : Val (norm f) w) : Val g (lift g w) := by
  apply hl
  simpa [← hk] using hw

#print axioms switch_literal
#print axioms relative_sign
#print axioms inverse_switch
#print axioms neutral_pad
#print axioms core_alias_lift
end Z1915
