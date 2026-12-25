import RankOneModCertificate
import PrimePowerHullIndependence

/-! Balanced polynomial-size normalized projective/rank-one certificate
independence in the actual distinct-prime restricted resource model. -/
namespace ATG.RankOneModCertificate
open ATG.TwoSorted FullFormula ATG.CanonicalStrings ATG.StandardV0
open ATG.CoordinateResourcePrograms ATG.MixedPortfolioLower ATGPaperIIIModTheory
noncomputable section

def RankOnePowerTheory (p : Nat) (s : FullFormula) : Prop :=
  V0.Axiom s ∨ ∃ e : Nat,s=rankOnly (p^(e+1))

theorem hull_satisfies_rankOnePowers (G : Seed) (hm : 0<G.m) :
    Satisfies (hull G) (RankOnePowerTheory G.m) := by
  intro s hs n z
  rcases hs with h | ⟨e,rfl⟩
  · exact actual_satisfies_V0 G s h n z
  · exact (rankOnly_iff _ (actual_satisfies_V0 G) _ (Nat.pow_pos hm) n z).mpr
      (hull_satisfies_primePowers G hm _ (Or.inr ⟨e,rfl⟩) n z)

/-- In both cases the actual source model has every fixed positive
p-power grant and omits the explicit q rank-one matrix witness. -/
theorem opposite_prime_rank_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬ Provable (PrimePowerTheory p) (rankOnly q) ∧
      ¬ Provable (PrimePowerTheory p) (.not (rankOnly q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance p q (actual_finite_avoidance p q hpq)
  constructor
  · have hM : Satisfies (hull G) (PrimePowerTheory p) := by
      rw [←hG]
      exact hull_satisfies_primePowers G (by rwa [hG])
    let n : NEnv (hull G) := fun _=>baseNum G
    let s : SEnv (hull G) := fun _=>inputStr G
    apply countermodel_nonproof _ hM n s
    intro h
    exact actual_omit_mod G q hq hfail
      ((rankOnly_iff _ (actual_satisfies_V0 G) q hq n s).mp h)
  · have hM : Satisfies stdCanonical (PrimePowerTheory p) := by
      intro s hs n z
      rcases hs with hs | ⟨e,rfl⟩
      · exact std_satisfies_V0 s hs n z
      · exact std_MOD_holds _ (Nat.pow_pos hp) n z
    let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let z : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ hM n z
      (fun h=>h ((rankOnly_iff _ std_satisfies_V0 q hq n z).mpr (std_MOD_holds q hq n z)))

theorem opposite_prime_rankonly_independence (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬ Provable (RankOnePowerTheory p) (rankOnly q) ∧
      ¬ Provable (RankOnePowerTheory p) (.not (rankOnly q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance p q (actual_finite_avoidance p q hpq)
  constructor
  · have hM : Satisfies (hull G) (RankOnePowerTheory p) := by
      rw [←hG]
      exact hull_satisfies_rankOnePowers G (by rwa [hG])
    let n : NEnv (hull G) := fun _=>baseNum G
    let s : SEnv (hull G) := fun _=>inputStr G
    apply countermodel_nonproof _ hM n s
    intro h
    exact actual_omit_mod G q hq hfail
      ((rankOnly_iff _ (actual_satisfies_V0 G) q hq n s).mp h)
  · have hM : Satisfies stdCanonical (RankOnePowerTheory p) := by
      intro s hs n z
      rcases hs with hs | ⟨e,rfl⟩
      · exact std_satisfies_V0 s hs n z
      · exact (rankOnly_iff _ std_satisfies_V0 _ (Nat.pow_pos hp) n z).mpr
          (std_MOD_holds _ (Nat.pow_pos hp) n z)
    let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let z : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ hM n z
      (fun h=>h ((rankOnly_iff _ std_satisfies_V0 q hq n z).mpr (std_MOD_holds q hq n z)))

#print axioms hull_satisfies_rankOnePowers
#print axioms opposite_prime_rank_independence
#print axioms opposite_prime_rankonly_independence
end
end ATG.RankOneModCertificate
