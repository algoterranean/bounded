import Std
namespace ROOT1375

theorem joint_transport_obstruction {F W Y V : Type}
    (Val : F → W → Prop) (Inv : Y → V → Prop) (y : Y)
    (L : List F) (B : Prop) (P : (F → W) → V)
    (hB : B) (hO : ∀ v, ¬Inv y v)
    (transport : B → ∀ (Wf : F → W), (∀ f ∈ L, Val f (Wf f)) → Inv y (P Wf)) :
    ¬ ∃ (Wf : F → W), ∀ f ∈ L, Val f (Wf f) := by
  intro h
  obtain ⟨Wf, valid⟩ := h
  exact hO (P Wf) (transport hB Wf valid)

theorem separate_yes_witness {F W R : Type}
    (Val : F → W → Prop) (Phys : F → R → Prop) (Yes : R → Prop)
    (f : F) (t : R) (a : W) (hp : Phys f t) (hy : Yes t)
    (ha : Val f a) :
    ∀ w : W, Phys f t ∧ ((Yes t ∧ Val f a) ∨ (¬ Yes t ∧ ¬Val f w)) :=
  fun _ => ⟨hp, Or.inl ⟨hy,ha⟩⟩

theorem no_safe_from_anchor {F W R Y V : Type}
    (Val : F → W → Prop) (Inv : Y → V → Prop)
    (Phys : F → R → Prop) (No : R → Prop) (P : F → R → W → V)
    (y : Y) (omitAnchor : ∀ v, ¬Inv y v)
    (cert : ∀ f t w, Phys f t → No t → Val f w → Inv y (P f t w)) :
    ∀ f t w, Phys f t → No t → ¬Val f w :=
  fun f t w hp hn hv => omitAnchor (P f t w) (cert f t w hp hn hv)

theorem list_yes_extension {F W R : Type}
    (Val : F → W → Prop) (Phys : F → R → Prop) (Yes : R → Prop)
    (L : List F) (rec : F → R) (Wf : F → W)
    (hp : ∀ f ∈ L, Phys f (rec f)) (hy : ∀ f ∈ L, Yes (rec f))
    (hw : ∀ f ∈ L, Val f (Wf f)) :
    ∀ f ∈ L, ∀ w : W,
      Phys f (rec f) ∧ ((Yes (rec f) ∧ Val f (Wf f)) ∨
        (¬Yes (rec f) ∧ ¬Val f w)) :=
  fun f hf w => separate_yes_witness Val Phys Yes f (rec f) (Wf f)
    (hp f hf) (hy f hf) (hw f hf) w

#print axioms joint_transport_obstruction
#print axioms separate_yes_witness
#print axioms no_safe_from_anchor
#print axioms list_yes_extension
end ROOT1375
