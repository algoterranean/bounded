import Std
namespace L1694
-- Both directions require actual objects, not merely a standard truth equivalence.
theorem fixed_source_iff {F P H : Type} (EF : F → P → Prop) (Path : F → H → Prop)
    (build : F → P → H) (extract : H → P)
    (forward : ∀ f p, EF f p → Path f (build f p))
    (back : ∀ f h, Path f h → EF f (extract h)) (f : F) :
    (∃ p, EF f p) ↔ ∃ h, Path f h := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨build f p, forward f p h⟩
  · rintro ⟨h,hh⟩
    exact ⟨extract h, back f h hh⟩
theorem capped_transfer {F P H : Type} (EF : F → P → Prop) (Path Clock : F → H → Prop)
    (build : F → P → H) (extract : H → P)
    (forward : ∀ f p, EF f p → Path f (build f p))
    (back : ∀ f h, Path f h → EF f (extract h))
    (cap : ∀ f h, Path f h → Clock f h) (f : F) :
    (∃ p, EF f p) ↔ ∃ h, Path f h ∧ Clock f h := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨build f p, forward f p h, cap f (build f p) (forward f p h)⟩
  · rintro ⟨h,hh,_⟩
    exact ⟨extract h, back f h hh⟩
theorem both_signed_sv {SAT EF : Prop} {H : Type} (Path : H → Prop)
    (bridge : EF ↔ ∃ h, Path h) (sound : EF → ¬ SAT)
    (complete : ¬ SAT → EF) : (¬ SAT) ↔ ∃ h, Path h :=
  ⟨fun h => bridge.mp (complete h), fun h => sound (bridge.mpr h)⟩
theorem sound_partial {S C : Prop} (h : S ∨ C) (negative : C → ¬ S) :
    C ↔ ¬ S := by
  exact ⟨negative, fun ns => h.elim (fun s => False.elim (ns s)) id⟩
#print axioms fixed_source_iff
#print axioms capped_transfer
#print axioms both_signed_sv
#print axioms sound_partial
end L1694
