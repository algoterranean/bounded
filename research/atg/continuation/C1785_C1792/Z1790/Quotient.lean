import Std
namespace Z1790
theorem factor_invariant {X Y Z : Type} (H : X → Y) (M : X → Z)
    (R : Y → Z) (factor : ∀ x, M x = R (H x))
    (x x' : X) (same : H x = H x') : M x = M x' := by
  rw [factor, factor, same]

theorem local_representative {X Y Z : Type} (H : X → Y)
    (M : X → Z) (R : Y → Z) (factor : ∀ x, M x = R (H x))
    (a : Y) (x : X) (hx : H x = a) : M x = R a := by rw [factor,hx]

theorem quotient_glue {Block Local X Y Z : Type}
    (H : Block → X → Y) (R : Local → Block → Y → Z)
    (M : Local → Block → X → Z)
    (factor : ∀ i b x, M i b x = R i b (H b x))
    (choose : Block → X) (ys : Block → Y)
    (rep : ∀ b, H b (choose b) = ys b) :
    ∀ i b, M i b (choose b) = R i b (ys b) := by
  intro i b
  rw [factor, rep]

theorem signed_leaf_contradiction {F W S : Type}
    (Val : F → W → Prop) (Signed : F → S → Prop)
    (safe : ∀ f w s, Val f w → Signed f s → False)
    (f g : F) (w : W) (map : W → W) (transport : Val f w → Val g (map w))
    (h : Val f w) (s : S) (hs : Signed g s) : False :=
  safe g (map w) s (transport h) hs

#print axioms factor_invariant
#print axioms local_representative
#print axioms quotient_glue
#print axioms signed_leaf_contradiction
end Z1790
