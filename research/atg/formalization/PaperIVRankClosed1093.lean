import RankOneModIndependence

/-! Closing the two literal free parameters of the already verified opposite-prime
rank-only sentence. This is exactly the universal closure in the manuscript,
not a new encoding or a new lower bound. -/
namespace ATG.RankOneModCertificate
open ATG.TwoSorted FullFormula ATG.CanonicalStrings ATG.StandardV0
open ATG.CoordinateResourcePrograms ATG.MixedPortfolioLower ATGPaperIIIModTheory
noncomputable section

def rankClosed (q : Nat) : FullFormula := .allN (.allS (rankOnly q))

theorem push_constant {α : Type} (x : α) :
    push x (fun _ => x) = (fun _ => x) := by
  funext i
  cases i <;> rfl

theorem rankClosed_from_models (T : Theory) (q : Nat) (hq : 0 < q)
    (G : Seed) (hHull : Satisfies (hull G) T)
    (hStd : Satisfies stdCanonical T)
    (hOmit : ¬ Holds (hull G) (fun _ => baseNum G) (fun _ => inputStr G) (MOD q)) :
    ¬ Provable T (rankClosed q) ∧ ¬ Provable T (.not (rankClosed q)) := by
  let n : NEnv (hull G) := fun _ => baseNum G
  let s : SEnv (hull G) := fun _ => inputStr G
  let n' : NEnv stdCanonical := fun _ => stdCanonical.zero
  let s' : SEnv stdCanonical := fun _ => ⟨[], Or.inl rfl⟩
  apply actual_independence stdCanonical (hull G) hStd hHull n' s' n s
  · change ∀ x : stdCanonical.Num, ∀ X : stdCanonical.Str,
      Holds stdCanonical (push x n') (push X s') (rankOnly q)
    intro x X
    exact (rankOnly_iff _ std_satisfies_V0 q hq _ _).mpr (std_MOD_holds q hq _ _)
  · intro h
    have hh := h (baseNum G) (inputStr G)
    change Holds (hull G) (push (baseNum G) n) (push (inputStr G) s) (rankOnly q) at hh
    have hc : Holds (hull G) n s (rankOnly q) := by
      simpa only [n,s,push_constant] using hh
    exact hOmit ((rankOnly_iff _ (actual_satisfies_V0 G) q hq n s).mp hc)

theorem opposite_prime_rank_closed_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ¬ Provable (PrimePowerTheory p) (rankClosed q) ∧
      ¬ Provable (PrimePowerTheory p) (.not (rankClosed q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance p q (actual_finite_avoidance p q hpq)
  have hM : Satisfies (hull G) (PrimePowerTheory p) := by
    rw [←hG]
    exact hull_satisfies_primePowers G (by rwa [hG])
  have hStd : Satisfies stdCanonical (PrimePowerTheory p) := by
    intro s hs n z
    rcases hs with hs | ⟨e,rfl⟩
    · exact std_satisfies_V0 s hs n z
    · exact std_MOD_holds _ (Nat.pow_pos hp) n z
  exact rankClosed_from_models _ q hq G hM hStd (actual_omit_mod G q hq hfail)

theorem opposite_prime_rankonly_closed_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ¬ Provable (RankOnePowerTheory p) (rankClosed q) ∧
      ¬ Provable (RankOnePowerTheory p) (.not (rankClosed q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance p q (actual_finite_avoidance p q hpq)
  have hM : Satisfies (hull G) (RankOnePowerTheory p) := by
    rw [←hG]
    exact hull_satisfies_rankOnePowers G (by rwa [hG])
  have hStd : Satisfies stdCanonical (RankOnePowerTheory p) := by
    intro s hs n z
    rcases hs with hs | ⟨e,rfl⟩
    · exact std_satisfies_V0 s hs n z
    · exact (rankOnly_iff _ std_satisfies_V0 _ (Nat.pow_pos hp) n z).mpr
        (std_MOD_holds _ (Nat.pow_pos hp) n z)
  exact rankClosed_from_models _ q hq G hM hStd (actual_omit_mod G q hq hfail)

#print axioms push_constant
#print axioms rankClosed_from_models
#print axioms opposite_prime_rank_closed_independence
#print axioms opposite_prime_rankonly_closed_independence
end
end ATG.RankOneModCertificate
