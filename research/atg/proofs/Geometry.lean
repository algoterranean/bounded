import Std

namespace TrackA.Geometry

-- PI-112. A row forbids a probe if a chosen name conflicts with it.
def allows {α : Type} (conflict : α → α → Prop) (sel : α → Prop) (u : α) :=
  ∀ x, sel x → ¬ conflict x u

theorem replace {α : Type} (f : α → α → Prop)
    (x y z : α → Prop)
    (same : ∀ u, z u → (allows f x u ↔ allows f y u)) :
    (∀ u, z u → allows f x u) ↔ (∀ u, z u → allows f y u) :=
  ⟨fun h u hu => (same u hu).mp (h u hu), fun h u hu => (same u hu).mpr (h u hu)⟩

theorem parent {α : Type} (f : α → α → Prop)
    (x y : α → Prop) (p : α) :
    allows f (fun a => x a ∨ y a) p ↔ allows f x p ∧ allows f y p := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩
  · intro h a ha
    exact ha.elim (h.left a) (h.right a)

-- E88. Zero/nonzero counts against all names already characterize realized sets.
def touches {α : Type} (f : α → α → Prop) (x : α → Prop) (l : α) :=
  ∃ u, allows f x u ∧ f l u

theorem inclusion {α : Type} (f : α → α → Prop)
    (x y : α → Prop) (h : ∀ l, touches f y l → touches f x l)
    (u : α) (hu : allows f y u) : allows f x u := by
  intro l hl hc
  obtain ⟨v,hv,conf⟩ := h l ⟨u,hu,hc⟩
  exact hv l hl conf

-- Integer form of G85a's joint budget inequalities.
theorem deficit (r u v d c : Nat) (a : u+d ≥ r) (b : v+2*d ≥ r)
    (z : u+v ≤ c) : c+3*d ≥ 2*r ∧ c+d ≥ r := by omega

end TrackA.Geometry
#print axioms TrackA.Geometry.replace
#print axioms TrackA.Geometry.parent
#print axioms TrackA.Geometry.inclusion
#print axioms TrackA.Geometry.deficit
