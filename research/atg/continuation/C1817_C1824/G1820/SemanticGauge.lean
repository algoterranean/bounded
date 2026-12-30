import Lean
namespace G1820

theorem receipt_safe {F G W U S : Type} (VF : F → W → Prop) (VG : G → U → Prop)
    (P : F → G → W → U) (Receipt : F → G → Prop) (Signed : G → S → Prop)
    (correct : ∀ f g w, Receipt f g → VF f w → VG g (P f g w))
    (safe : ∀ g s u, Signed g s → ¬VG g u)
    (f : F) (g : G) (s : S) (w : W)
    (hr : Receipt f g) (hs : Signed g s) : ¬ VF f w := by
  intro hw
  exact safe g s (P f g w) hs (correct f g w hr hw)

theorem actual_lift {F G W U : Type} (VF : F → W → Prop) (VG : G → U → Prop)
    (L : F → G → U → W) (Receipt : F → G → Prop)
    (correct : ∀ f g u, Receipt f g → VG g u → VF f (L f g u))
    (f : F) (g : G) (u : U) (hr : Receipt f g) (hu : VG g u) :
    VF f (L f g u) := correct f g u hr hu

theorem identity_block_solution {I : Type} (rhs contribution : I → Bool) :
    ∃ x : I → Bool, ∀ i, xor (x i) (contribution i) = rhs i := by
  refine ⟨fun i => xor (rhs i) (contribution i), ?_⟩
  intro i
  cases h₁ : rhs i <;> cases h₂ : contribution i <;> simp [h₁,h₂]

theorem semantic_label_replay {Q G R : Type}
    (core : Q → G) (reply : Q → G → R) (ok : Q → R → Prop)
    (g : G) (q : Q) (same : core q = g)
    (good : ∀ q, ok q (reply q (core q))) :
    ok q (reply q g) := by
  rw [←same]
  exact good q

#print axioms receipt_safe
#print axioms actual_lift
#print axioms identity_block_solution
#print axioms semantic_label_replay
end G1820
