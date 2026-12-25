import TV0MixedModularCeiling
import GuardedClosedTwoPrime

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIModTheory ATGPaperIIINativeOnly ATGPaperIIIV0Arith
noncomputable section

theorem closedSeed_satisfies (M : Model) (T : Theory) (hT : Satisfies M T) :
    Satisfies M (closedSeed T) := by
  intro z hz n s
  obtain ⟨w,hw,rfl⟩ := hz
  exact sound (universalClose_provable w (.axiomOf hw)) M hT n s (by simp [ContextHolds])

theorem TV0_satisfies_closedTwoPrimeZero (M : Model) (hTV : Satisfies M TV0Axiom)
    (p q : Nat) [Fact p.Prime] [Fact q.Prime] (s t : ℝ) :
    Satisfies M (closedTwoPrime p q s t 0) :=
  closedSeed_satisfies M _ (TV0_satisfies_twoPrimeZero M hTV p q s t)

/-- An actual model of the pure mixed two-prime theory violating full TV0,
    not just a separate model of some finite subset of its axioms. -/
theorem twoPrime_semantic_strict_ceiling (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (hs1 : s<1) (hb : b≤s) :
    ∃ G : GuardedSeed,Satisfies (hull G) (twoPrimeCut p q s t b) ∧
      ¬Satisfies (hull G) TV0Axiom := by
  obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hs.le hs1 le_rfl
  obtain ⟨e,f,he,hf,hef,hlo',hhi'⟩ := exists_rate_between (rate_pos ha hd).le (rate_proper hd had) le_rfl
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed q p (Ne.symm hpq) ha hd hf ((rate_lt_iff hd hf).mp hlo') hef
  have hp := (Fact.out : p.Prime).pos
  have homit := actual_omit_guardedModGrant G e f (a*f+2*e*d) (3*d*f) p hp hL hhost hguard hfail
  refine ⟨G,?_,?_⟩
  · intro z hz n ss
    obtain ⟨u,v,hu,hv,huv,hr,hproof⟩ := twoPrime_ax_into_upperAug p q hs hs1.le hb z hz
    have hpr := upperAug_mono q hv ((rate_le_iff hv hd).mp (hr.trans hlo).le) _ hproof
    exact sound hpr (hull G) hsource n ss (by simp [ContextHolds])
  · intro hTV
    apply homit
    intro _
    have HV := actual_satisfies_V0 G
    exact (nativeOnly_iff _ HV p hp _ _).mp
      (TV0_satisfies_nativeOnly (basic_facts _ HV (fun _=>inputStr G)) HV (fun _=>inputStr G) _ hTV p hp _ _)

/-- A bare V0 model that really omits an axiom below a positive
    modular coordinate. -/
theorem twoPrime_semantic_strict_base (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) :
    ∃ G : GuardedSeed,Satisfies (hull G) V0.Axiom ∧
      ¬Satisfies (hull G) (twoPrimeCut p q s t b) := by
  obtain ⟨e,f,he,hf,hef,_,hhi⟩ := exists_rate_between (x:=0) le_rfl hs hs1
  obtain ⟨a,d,ha,hd,had,_,hhi'⟩ := exists_rate_between (x:=0) le_rfl (rate_pos he hf) (rate_proper hf hef).le
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed q p (Ne.symm hpq) ha hd hf ((rate_lt_iff hd hf).mp hhi') hef
  have hp := (Fact.out : p.Prime).pos
  have homit := actual_omit_guardedModGrant G e f (a*f+2*e*d) (3*d*f) p hp hL hhost hguard hfail
  refine ⟨G,actual_satisfies_V0 G,?_⟩
  intro h
  have hax : twoPrimeCut p q s t b (guardedNativeGrant e f p) :=
    Or.inr (Or.inl ⟨e,f,0,he,hf,hef,hhi,by simp⟩)
  have hh := h _ hax (targetEnv G (a*f+2*e*d) (3*d*f) p) (fun _=>inputStr G)
  apply homit
  intro hg
  exact (nativeOnly_iff _ (actual_satisfies_V0 G) p hp _ _).mp (hh hg)

def closedMixedPareto (p q : Nat) (x : ParetoParameter) : Theory :=
  closedTwoPrimeConsequences p q (1-x.val) x.val 0

theorem closedMixedPareto_inclusion_eq (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x y : ParetoParameter) :
    (∀ z,closedMixedPareto p q x z→closedMixedPareto p q y z) ↔ x=y := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  have hy₁ : 0<y.val := y.property.1
  have hy₂ : y.val<1/3 := y.property.2
  change (∀ z,closedTwoPrimeConsequences p q (1-x.val) x.val 0 z→
    closedTwoPrimeConsequences p q (1-y.val) y.val 0 z) ↔ x=y
  rw [closedTwoPrime_order p q hpq (by linarith : 0<1-x.val) hx₁
    (by linarith : 0<1-y.val) hy₁ (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hx₁.le (by linarith) hy₁.le]
  constructor
  · intro h; apply Subtype.ext; linarith [h.1,h.2]
  · intro h; subst y; exact ⟨le_rfl,le_rfl⟩

theorem closedMixedPareto_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Function.Injective (closedMixedPareto p q) := by
  intro x y h
  apply (closedMixedPareto_inclusion_eq p q hpq x y).mp
  intro z hz
  rwa [h] at hz

open scoped Cardinal
theorem closedMixedPareto_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (closedMixedPareto p q))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq (closedMixedPareto p q) (closedMixedPareto_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1/3)

#print axioms closedSeed_satisfies
#print axioms TV0_satisfies_closedTwoPrimeZero
#print axioms twoPrime_semantic_strict_ceiling
#print axioms twoPrime_semantic_strict_base
#print axioms closedMixedPareto_inclusion_eq
#print axioms closedMixedPareto_continuum
end
end ATG.GuardedResourcePrograms
