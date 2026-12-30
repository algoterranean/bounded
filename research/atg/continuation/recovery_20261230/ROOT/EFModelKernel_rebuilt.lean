import Std
namespace EFModelKernel
variable {M : Type} (Taut : M → Prop) (Falsifier Proof : M → M → Prop)
variable (len : M → Nat) (seed : M) (smash : Nat → Nat)
theorem dichotomy_completes
    (dichotomy : ∀ f, (∃ x, Falsifier f x) ∨ (∃ p, Proof f p))
    (guard : ∀ f x, Taut f → ¬ Falsifier f x) :
    ∀ f, Taut f → ∃ p, Proof f p := by
  intro f ht
  rcases dichotomy f with ⟨x, hx⟩ | ⟨p, hp⟩
  · exact False.elim (guard f x ht hx)
  · exact ⟨p, hp⟩
theorem bounded_complete
    (complete : ∀ f, Taut f → ∃ p, Proof f p)
    (budget : ∀ p f, len seed ≤ len f → len p ≤ smash (len f)) :
    ∀ f, len seed ≤ len f → Taut f → ∃ p, Proof f p ∧ len p ≤ smash (len f) := by
  intro f hf ht
  obtain ⟨p, hp⟩ := complete f ht
  exact ⟨p, hp, budget p f hf⟩
theorem no_cofinal_hardness
    (dichotomy : ∀ f, (∃ x, Falsifier f x) ∨ (∃ p, Proof f p))
    (guard : ∀ f x, Taut f → ¬ Falsifier f x)
    (budget : ∀ p f, len seed ≤ len f → len p ≤ smash (len f)) :
    ¬ (∀ a, ∃ f, len a ≤ len f ∧ Taut f ∧
        ∀ p, len p ≤ smash (len f) → ¬ Proof f p) := by
  intro hard
  obtain ⟨f, hf, ht, hhard⟩ := hard seed
  obtain ⟨p, hp, hb⟩ :=
    bounded_complete Taut Proof len seed smash
      (dichotomy_completes Taut Falsifier Proof dichotomy guard) budget f hf ht
  exact hhard p hb hp
theorem external_degree_budget {L : Type} (le : L → L → Prop)
    (power : L → Nat → L) (sm : L → L) (m l p : L)
    (trans : ∀ {a b c}, le a b → le b c → le a c)
    (dominates : ∀ k : Nat, le (power m k) (sm l))
    (p_poly : ∃ k : Nat, le p (power m k)) :
    le p (sm l) := by
  obtain ⟨k, hk⟩ := p_poly
  exact trans hk (dominates k)
#print axioms dichotomy_completes
#print axioms bounded_complete
#print axioms no_cofinal_hardness
#print axioms external_degree_budget
end EFModelKernel
