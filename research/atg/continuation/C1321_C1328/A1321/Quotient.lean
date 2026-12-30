import Std

-- Finite quotient core. The actual native compiler and ordinary PV proof
-- interpretation are external to this lightweight logic check.
theorem maximal_table_no_bad
    {F C W V : Type} (κ : F → C) (menu table : C → Prop)
    (valid : F → W → Prop) (rvalid : C → V → Prop)
    (no : F → Prop)
    (down : ∀ f w, valid f w → ∃ v, rvalid (κ f) v)
    (maximal : ∀ c, menu c → (∃ v, rvalid c v) → table c)
    (accepted : ∀ f, table (κ f) → ¬ no f) :
    ¬ ∃ f w, menu (κ f) ∧ no f ∧ valid f w := by
  rintro ⟨f,w,hm,hn,hv⟩
  exact accepted f (maximal (κ f) hm (down f w hv)) hn

theorem patch_adds_fresh_class
    {F C W : Type} (κ : F → C) (table : C → Prop)
    (valid : F → W → Prop) (no : F → Prop)
    (accepted : ∀ f, table (κ f) → ¬ no f)
    {f : F} {w : W} (hno : no f) (_hv : valid f w) : ¬ table (κ f) := by
  intro ht
  exact accepted f ht hno

theorem witness_transport_transitive
    {F C W V : Type} (κ : F → C) (valid : F → W → Prop)
    (rvalid : C → V → Prop)
    (down : ∀ f w, valid f w → ∃ v, rvalid (κ f) v)
    (up : ∀ f v, rvalid (κ f) v → ∃ w, valid f w)
    {f g : F} (he : κ f = κ g) (hf : ∃ w, valid f w) : ∃ w, valid g w := by
  obtain ⟨w,hw⟩ := hf
  obtain ⟨v,hv⟩ := down f w hw
  rw [he] at hv
  exact up g v hv

#print axioms maximal_table_no_bad
#print axioms patch_adds_fresh_class
#print axioms witness_transport_transitive
