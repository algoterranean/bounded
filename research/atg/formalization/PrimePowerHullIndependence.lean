import MixedPortfolioLower

/-! The same actual restricted-resource hull satisfies all separately fixed
positive powers of its prime, in both literal residue and physical scanner
presentations. The opposite-prime omission survives their entire union. -/
namespace ATG.MixedPortfolioLower
open ATG.TwoSorted FullFormula ATG.CanonicalStrings ATG.StandardV0
open ATG.CoordinateResourcePrograms ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIModEntail
noncomputable section

def PrimePowerTheory (p : Nat) (s : FullFormula) : Prop :=
  V0.Axiom s ∨ ∃ e : Nat,s=MOD (p^(e+1))

def NativePowerTheory (p : Nat) (s : FullFormula) : Prop :=
  V0.Axiom s ∨ ∃ e : Nat,s=nativeOnly (p^(e+1))

theorem hull_satisfies_primePowers (G : Seed) (hm : 0<G.m) :
    Satisfies (hull G) (PrimePowerTheory G.m) := by
  intro s hs n z
  rcases hs with h | ⟨e,rfl⟩
  · exact actual_satisfies_V0 G s h n z
  · have h := (ATGPaperIIIV0Mod.primePower_guarded_iff_V0 (hull G) (fun _=>True)
        G.m e hm (actual_satisfies_V0 G)).mpr (fun n _ s=>actual_MOD G hm n s)
    exact h n trivial z

theorem hull_satisfies_nativePowers (G : Seed) (hm : 0<G.m) :
    Satisfies (hull G) (NativePowerTheory G.m) := by
  intro s hs n z
  rcases hs with h | ⟨e,rfl⟩
  · exact actual_satisfies_V0 G s h n z
  · exact (nativeOnly_iff _ (actual_satisfies_V0 G) _ (Nat.pow_pos hm) n z).mpr
      (hull_satisfies_primePowers G hm _ (Or.inr ⟨e,rfl⟩) n z)

theorem opposite_prime_independence_all_powers (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬ Provable (PrimePowerTheory p) (MOD q) ∧ ¬ Provable (PrimePowerTheory p) (.not (MOD q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance p q (actual_finite_avoidance p q hpq)
  constructor
  · have hM : Satisfies (hull G) (PrimePowerTheory p) := by
      rw [←hG]
      exact hull_satisfies_primePowers G (by rwa [hG])
    exact countermodel_nonproof _ hM (fun _=>baseNum G) (fun _=>inputStr G)
      (actual_omit_mod G q hq hfail)
  · have hM : Satisfies stdCanonical (PrimePowerTheory p) := by
      intro s hs n z
      rcases hs with hs | ⟨e,rfl⟩
      · exact std_satisfies_V0 s hs n z
      · exact std_MOD_holds _ (Nat.pow_pos hp) n z
    exact countermodel_nonproof _ hM (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩)
      (fun h=>h (std_MOD_holds q hq _ _))

theorem opposite_prime_native_independence_all_powers (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    ¬ Provable (NativePowerTheory p) (nativeOnly q) ∧
    ¬ Provable (NativePowerTheory p) (.not (nativeOnly q)) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance p q (actual_finite_avoidance p q hpq)
  constructor
  · have hM : Satisfies (hull G) (NativePowerTheory p) := by
      rw [←hG]
      exact hull_satisfies_nativePowers G (by rwa [hG])
    let n : NEnv (hull G) := fun _=>baseNum G
    let s : SEnv (hull G) := fun _=>inputStr G
    apply countermodel_nonproof _ hM n s
    intro h
    exact actual_omit_mod G q hq hfail
      ((nativeOnly_iff _ (actual_satisfies_V0 G) q hq n s).mp h)
  · have hM : Satisfies stdCanonical (NativePowerTheory p) := by
      intro s hs n z
      rcases hs with hs | ⟨e,rfl⟩
      · exact std_satisfies_V0 s hs n z
      · exact (nativeOnly_iff _ std_satisfies_V0 _ (Nat.pow_pos hp) n z).mpr
          (std_MOD_holds _ (Nat.pow_pos hp) n z)
    let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let z : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof _ hM n z
      (fun h=>h ((nativeOnly_iff _ std_satisfies_V0 q hq n z).mpr (std_MOD_holds q hq n z)))

#print axioms hull_satisfies_primePowers
#print axioms hull_satisfies_nativePowers
#print axioms opposite_prime_independence_all_powers
#print axioms opposite_prime_native_independence_all_powers
end
end ATG.MixedPortfolioLower
