import Std
namespace PrimalityBoundary2979

variable {X Pack : Type} (Prime AKS : X → Prop)
variable (Factor : X → Pack → Prop) (members : Pack → X → Prop)
def Complete : Prop := ∀ x, Prime x → AKS x
def DivFactor : Prop := ∀ x, ∃ a, Factor x a ∧ ∀ p, members a p → Prime p
def CheckedFactor : Prop := ∀ x, ∃ a, Factor x a ∧ ∀ p, members a p → AKS p

-- Membership means a represented member, not every ambient index.
-- Actual S₂¹ pure factorization and the first-bad-index FP scan are
-- instantiated externally. This is their first-order logical kernel.
theorem complete_factor (h : DivFactor Prime Factor members)
    (hc : Complete Prime AKS) : CheckedFactor AKS Factor members := by
  intro x
  obtain ⟨a,ha,hp⟩ := h x
  exact ⟨a,ha,fun p hm => hc p (hp p hm)⟩

-- An internally prime integer has only the singleton legal factor
-- pack, expressed by the actual standard universal roster identity.
theorem factor_complete (h : CheckedFactor AKS Factor members)
    (hs : ∀ x a, Prime x → Factor x a → members a x) :
    Complete Prime AKS := by
  intro x hx
  obtain ⟨a,ha,hA⟩ := h x
  exact hA x (hs x a hx ha)

-- Omitted actual relation transfers by true universal-open identity
-- of a fixed represented projection; standard-totality of V separate.
theorem omit_projection {W Z : Type} (R : X → W → Prop)
    (V : X → Z → Prop) (project : X → Z → W)
    (sound : ∀ x z, V x z → R x (project x z))
    (x : X) (hmiss : ¬∃ w, R x w) : ¬∃ z, V x z := by
  intro h
  obtain ⟨z,hz⟩ := h
  exact hmiss ⟨project x z,sound x z hz⟩

-- One fixed internally prime AKS-rejected point contradicts
-- any premise that implies exact algorithm completeness.
theorem omit_gflt (p : X) (hp : Prime p) (hn : ¬AKS p)
    (GFLT : Prop) (bridge : GFLT → Complete Prime AKS) : ¬GFLT :=
  fun hg => hn (bridge hg p hp)

theorem no_prime_certificate {I Z : Type} (C : I → X → Z → Prop)
    (sound : ∀ i p z, C i p z → AKS p)
    (p : X) (hn : ¬ AKS p) : ∀ i, ¬∃ z, C i p z := by
  intro i h
  obtain ⟨z,hz⟩ := h
  exact hn (sound i p z hz)

theorem all_tests_reject {I : Type} (test : I → X → Prop)
    (agree : ∀ i p, test i p ↔ AKS p)
    (p : X) (hn : ¬AKS p) : ∀ i, ¬test i p :=
  fun i h => hn ((agree i p).mp h)

#print axioms complete_factor
#print axioms factor_complete
#print axioms omit_projection
#print axioms omit_gflt
#print axioms no_prime_certificate
#print axioms all_tests_reject
end PrimalityBoundary2979
