import Std

namespace ATGRoot1751

theorem one_sided_sound (SF SG R : Prop)
    (forward : R → SF → SG) (negative : ¬SG) (cert : R) : ¬SF :=
  fun sf => negative (forward cert sf)

theorem reverse_target_negative (SF SG : Prop)
    (reverse : SG → SF) (negative : ¬SF) : ¬SG :=
  fun sg => negative (reverse sg)

theorem advice_sound {F G D : Type}
    (satF : F → Prop) (satG : G → Prop) (R : F → G → D → Prop)
    (menu : G → Prop) (genuine : ∀ g, menu g → ¬satG g)
    (forward : ∀ f g z, R f g z → satF f → satG g)
    (f : F) (acc : ∃ g z, menu g ∧ R f g z) : ¬satF f := by
  obtain ⟨g,z,hm,hr⟩ := acc
  exact one_sided_sound (satF f) (satG g) (R f g z) (forward f g z) (genuine g hm) hr

theorem advice_complete {F G D : Type}
    (satF : F → Prop) (satG : G → Prop) (R : F → G → D → Prop)
    (menu : G → Prop)
    (cover : ∀ f, ¬satF f → ∃ g z, menu g ∧ R f g z ∧ (satG g → satF f))
    (f : F) (negative : ¬satF f) :
    ∃ g z, (menu g ∧ ¬satG g) ∧ R f g z := by
  obtain ⟨g,z,hm,hr,rev⟩ := cover f negative
  exact ⟨g,z,⟨hm,reverse_target_negative (satF f) (satG g) rev negative⟩,hr⟩

theorem menu_exact {F G D : Type}
    (satF : F → Prop) (satG : G → Prop) (R : F → G → D → Prop)
    (menu : G → Prop)
    (forward : ∀ f g z, R f g z → satF f → satG g)
    (cover : ∀ f, ¬satF f → ∃ g z, menu g ∧ R f g z ∧ (satG g → satF f))
    (f : F) :
    (∃ g z, (menu g ∧ ¬satG g) ∧ R f g z) ↔ ¬satF f := by
  constructor
  · exact advice_sound satF satG R (fun g => menu g ∧ ¬satG g) (fun _ h => h.2) forward f
  · exact advice_complete satF satG R menu cover f

#print axioms one_sided_sound
#print axioms reverse_target_negative
#print axioms advice_sound
#print axioms advice_complete
#print axioms menu_exact
end ATGRoot1751
