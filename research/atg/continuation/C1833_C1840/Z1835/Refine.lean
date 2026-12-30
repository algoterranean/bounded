import Std
namespace Z1835
theorem expansion_consumes (other parent children : Nat)
    (h : children < parent) : other + children < other + parent := by omega

theorem solved_consumes (other cost : Nat) (h : 0<cost) : other<other+cost := by omega

theorem chosen_recipe_range {W Recipe State : Type} (choose : W → Recipe)
    (refine : Recipe → State) (w : W) :
    refine (choose w) = (fun r => refine r) (choose w) := rfl

theorem local_projection_compose {F G H W : Type}
    (ValF : F → W → Prop) (ValG : G → W → Prop) (ValH : H → W → Prop)
    (f : F) (g : G) (h : H) (map₁ map₂ : W → W)
    (p₁ : ∀ w, ValF f w → ValG g (map₁ w))
    (p₂ : ∀ w, ValG g w → ValH h (map₂ w))
    (w : W) (hw : ValF f w) : ValH h (map₂ (map₁ w)) :=
  p₂ _ (p₁ _ hw)

theorem safe_negative_leaf {F W S : Type}
    (Val : F → W → Prop) (Signed : F → S → Prop)
    (CheckedNeg : F → Prop)
    (safeSign : ∀ f w s, Val f w → Signed f s → False)
    (safeNeg : ∀ f w, Val f w → CheckedNeg f → False)
    (f : F) (w : W) (hw : Val f w)
    (bad : CheckedNeg f ∨ ∃ s, Signed f s) : False := by
  rcases bad with hn | ⟨s,hs⟩
  · exact safeNeg f w hw hn
  · exact safeSign f w s hw hs

#print axioms expansion_consumes
#print axioms solved_consumes
#print axioms chosen_recipe_range
#print axioms local_projection_compose
#print axioms safe_negative_leaf
end Z1835
