import Std
namespace Z2075

theorem returning_candidate_cover {C X W : Type}
    (Return : C → Prop) (Allowed : X → Prop)
    (actual : C → W) (forecast : X → W)
    (Menu : W → Prop)
    (chart : ∀ c, Return c → ∃ x, Allowed x ∧ forecast x=actual c)
    (cover : ∀ x, Allowed x → Menu (forecast x))
    (c : C) (hc : Return c) : Menu (actual c) := by
  obtain ⟨x,hx,he⟩ := chart c hc
  exact he ▸ cover x hx

theorem early_no_excludes_return {C W : Type} (Return : C → Prop)
    (actual : C → W) (Val Menu : W → Prop)
    (cover : ∀ c, Return c → Menu (actual c))
    (noValid : ∀ w, Menu w → ¬ Val w) :
    ∀ c, Return c → ¬ Val (actual c) :=
  fun c hc => noValid _ (cover c hc)

theorem forward_projection_suffices {A B W : Type}
    (Actual : A → Prop) (Reduced : B → Prop)
    (p : A → B) (f : B → W) (g : A → W)
    (forward : ∀ a, Actual a → Reduced (p a))
    (factor : ∀ a, Actual a → f (p a)=g a)
    (a : A) (ha : Actual a) :
    ∃ b, Reduced b ∧ f b=g a := ⟨p a,forward a ha,factor a ha⟩

theorem all_witness_transport_menu {A W : Type}
    (Val2 : A → Prop) (Val1 Menu : W → Prop) (returnMap : A → W)
    (total : ∀ a, Val2 a → Val1 (returnMap a))
    (cover : ∀ a, Val2 a → Menu (returnMap a))
    (inhabited : ∃ a, Val2 a) :
    ∃ w, Menu w ∧ Val1 w := by
  obtain ⟨a,h⟩ := inhabited
  exact ⟨returnMap a,cover a h,total a h⟩

theorem checked_candidate {W : Type} (Val : W → Prop)
    (w : W) (h : Val w) : ∃ z, Val z := ⟨w,h⟩

theorem conditional_image {A W : Type} (Env Branch : A → Prop)
    (out : A → W) (Menu : W → Prop)
    (cover : ∀ a, Env a → Branch a → Menu (out a))
    (a : A) (he : Env a) (hb : Branch a) : Menu (out a) :=
  cover a he hb

theorem irrelevant_branch_not_needed {A W : Type}
    (Y N : A → W) (b : A → Bool) (a : A) (h : b a=true) :
    (if b a then Y a else N a)=Y a := by
  rw [h]
  rfl

#print axioms returning_candidate_cover
#print axioms early_no_excludes_return
#print axioms forward_projection_suffices
#print axioms all_witness_transport_menu
#print axioms checked_candidate
#print axioms conditional_image
#print axioms irrelevant_branch_not_needed
end Z2075
