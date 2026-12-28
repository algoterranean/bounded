import Std
namespace ROOT1383

theorem physical_safe_from_invariants {F W R Y V : Type}
    (Phys : F → R → Prop) (No : R → Prop) (Val : F → W → Prop)
    (Inv : Y → V → Prop) (Phi : F → R) (P : F → W → V) (y : Y)
    (total : ∀ f, Phys f (Phi f))
    (trans : ∀ f w, No (Phi f) → Val f w → Inv y (P f w))
    (omitAnchor : ∀ v, ¬Inv y v) :
    ∀ f, Phys f (Phi f) ∧ (No (Phi f) → ∀ w, ¬Val f w) := by
  intro f
  exact ⟨total f, fun hn w hv => omitAnchor (P f w) (trans f w hn hv)⟩

theorem contextual_certificate {W V : Type}
    (Valid : W → Prop) (Inv : V → Prop) (B : Prop)
    (PhysViolation LowerTransportViolation : Prop)
    (guard : B)
    (certificate : ∀ w, B → Valid w →
      (∃ v, Inv v) ∨ PhysViolation ∨ LowerTransportViolation)
    (physical : ¬PhysViolation)
    (lower : ¬LowerTransportViolation)
    (w : W) (hw : Valid w) :
    ∃ v, Inv v := by
  rcases certificate w guard hw with hi | hp | hl
  · exact hi
  · exact False.elim (physical hp)
  · exact False.elim (lower hl)

theorem contextual_negative {W V : Type}
    (Valid : W → Prop) (Inv : V → Prop) (B : Prop)
    (pv tv : Prop)
    (guard : B)
    (certificate : ∀ w, B → Valid w → (∃ v, Inv v) ∨ pv ∨ tv)
    (physical : ¬pv) (lower : ¬tv) (anchor : ∀ v, ¬Inv v) :
    ∀ w, ¬Valid w := by
  intro w hw
  obtain ⟨v,hv⟩ := contextual_certificate Valid Inv B pv tv guard certificate physical lower w hw
  exact anchor v hv

theorem same_rank_not_direct :
    ∃ (Valid Inv Violation : Prop), Valid ∧ ¬Inv ∧ Violation ∧
      (Valid → Inv ∨ Violation) := by
  exact ⟨True,False,True,trivial,id,trivial,fun _ => Or.inr trivial⟩

#print axioms physical_safe_from_invariants
#print axioms contextual_certificate
#print axioms contextual_negative
#print axioms same_rank_not_direct
end ROOT1383
