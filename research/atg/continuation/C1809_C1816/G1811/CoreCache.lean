import Lean
namespace G1811
theorem padding_group_margin (b c D j : Nat) (hb : 1<b) (hj : D≤j)
    (h : c+1 < D*(b-1)) : c+j+1 < b*j := by
  have hm : D*(b-1) ≤ j*(b-1) := Nat.mul_le_mul_right (b-1) hj
  have heq : j*(b-1)+j = j*b := by
    rw [← Nat.mul_succ]; congr 1; omega
  rw [Nat.mul_comm b j]
  omega

theorem linear_menu_margin (c D j : Nat) (hj : D≤j) (hd : 2*c+1<D) :
    2*c+j+1 < 2*j := by omega

theorem core_reuse {F G S : Type} (N : F → G) (Check : G → S → Prop)
    (F₁ F₂ : F) (s : S) (h : N F₁ = N F₂) (hs : Check (N F₁) s) :
    Check (N F₂) s := h ▸ hs

theorem unsafe_projects {F G W U : Type} (N : F → G)
    (Val : F → W → Prop) (CoreVal : G → U → Prop)
    (project : F → W → U)
    (h : ∀ f w, Val f w → CoreVal (N f) (project f w))
    (f : F) (w : W) (hw : Val f w) : CoreVal (N f) (project f w) :=
  h f w hw
#print axioms padding_group_margin
#print axioms linear_menu_margin
#print axioms core_reuse
#print axioms unsafe_projects
end G1811
