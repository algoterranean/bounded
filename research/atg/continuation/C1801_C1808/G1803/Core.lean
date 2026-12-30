import Lean
namespace G1803
theorem projection_lift {F G : Type} (VF : F → Prop) (VG : G → Prop)
    (p : F → G) (l : G → F)
    (hp : ∀ w, VF w → VG (p w))
    (hl : ∀ u, VG u → VF (l u))
    (w : F) (hw : VF w) : VF (l (p w)) :=
  hl (p w) (hp w hw)

theorem deterministic_image {F G : Type} (p : F → G) (l : G → F)
    (w₁ w₂ : F) (h : p w₁ = p w₂) : l (p w₁) = l (p w₂) := congrArg l h

theorem bounded_decoder_cover {F G R : Type} (p : F → G) (l : G → F)
    (dec : F → R) (w : F) (r : R) (h : dec (l (p w)) = r) :
    ∃ u, dec (l u) = r := ⟨p w,h⟩

theorem padding_margin (b w a D : Nat) (h : w*a < b*D)
    (N : Nat) (hN : 1<N) : N^(w*a) < N^(b*D) :=
  Nat.pow_lt_pow_right hN h

#print axioms projection_lift
#print axioms deterministic_image
#print axioms bounded_decoder_cover
#print axioms padding_margin
end G1803
