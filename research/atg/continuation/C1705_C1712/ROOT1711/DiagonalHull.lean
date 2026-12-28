import Std
namespace ROOT1711

theorem accepts_positive_defeats {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop)
    (f : F) (w : W) (c : C)
    (hw : Val f w) (hc : Accept f c) :
    ¬ ((¬ ∃ w, Val f w) ↔ ∃ c, Accept f c) := by
  intro h
  exact (h.mpr ⟨c,hc⟩) ⟨w,hw⟩

theorem reserved_negative_defeats {F W C : Type}
    (Val : F → W → Prop) (Accept : F → C → Prop)
    (f : F) (hv : ∀ w, ¬ Val f w)
    (hc : ∀ c, ¬ Accept f c) :
    ¬ ((¬ ∃ w, Val f w) ↔ ∃ c, Accept f c) := by
  intro h
  have hneg : ¬ ∃ w, Val f w := by
    rintro ⟨w,hw⟩
    exact hv w hw
  obtain ⟨c,hc'⟩ := h.mp hneg
  exact hc c hc'

theorem omission_preserved_under_hull_inclusion {X : Type}
    (Small Large Pred : X → Prop)
    (inc : ∀ x, Small x → Large x)
    (hOmit : ∀ x, Large x → ¬ Pred x) :
    ∀ x, Small x → ¬ Pred x :=
  fun x hx => hOmit x (inc x hx)

theorem old_open_accept_persists {X : Type}
    (Old New Pred : X → Prop)
    (inc : ∀ x, Old x → New x)
    (accept : ∃ x, Old x ∧ Pred x) :
    ∃ x, New x ∧ Pred x := by
  obtain ⟨x,hx,hp⟩ := accept
  exact ⟨x,inc x hx,hp⟩

theorem diagonal_kills_all {F W C E : Type}
    (Val : F → W → Prop) (Accept : E → F → C → Prop)
    (defeat : ∀ e, ∃ f,
      ((∃ w, Val f w) ∧ ∃ c, Accept e f c) ∨
      ((∀ w, ¬ Val f w) ∧ (∀ c, ¬ Accept e f c))) :
    ¬ ∃ e, ∀ f, (¬ ∃ w, Val f w) ↔ ∃ c, Accept e f c := by
  rintro ⟨e,he⟩
  obtain ⟨f,hbad⟩ := defeat e
  rcases hbad with ⟨⟨w,hw⟩,⟨c,hc⟩⟩ | ⟨hv,hc⟩
  · exact accepts_positive_defeats Val (Accept e) f w c hw hc (he f)
  · exact reserved_negative_defeats Val (Accept e) f hv hc (he f)

theorem all_checker_omissions_of_ambient_sat {F W C : Type}
    (Val : F → W → Prop) (Ref : Nat → F → C → Prop)
    (sound : ∀ j f c w, Ref j f c → Val f w → False)
    (f : F) (w : W) (hw : Val f w) :
    ∀ j c, ¬ Ref j f c :=
  fun j c hc => sound j f c w hc hw

#print axioms accepts_positive_defeats
#print axioms reserved_negative_defeats
#print axioms omission_preserved_under_hull_inclusion
#print axioms old_open_accept_persists
#print axioms diagonal_kills_all
#print axioms all_checker_omissions_of_ambient_sat
end ROOT1711
