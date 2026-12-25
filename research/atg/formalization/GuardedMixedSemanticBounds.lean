import GuardedCrossSemanticOrder

/-! Paper III Rev941 mixed-prime baseline and possible synergy bounds.
Theorems here use one actual whole-family countermodel for each
forbidden target, not two separate countermodels for a disjunction. -/
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIModNative PaperI.Native
noncomputable section

theorem actual_twoPrime_upperAug_model (p q : Nat) [Fact p.Prime]
    {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hbs : b≤s)
    {c e : Nat} (he : 0<e) (hcap : s≤rate c e)
    (M : Model) (HM : Satisfies M (upperAug q c e)) :
    Satisfies M (closedTwoPrime p q s t b) := by
  apply closedSeed_satisfies
  intro z hz n ss
  obtain ⟨u,v,hu,hv,huv,hr,hproof⟩ := twoPrime_ax_into_upperAug p q hs hs1 hbs z hz
  have hr' : rate u v≤rate c e := hr.le.trans hcap
  have hp := upperAug_mono q hv ((rate_le_iff hv he).mp hr') _ hproof
  exact sound hp M HM n ss (by simp [ContextHolds])

/-- Any fixed target modulus with a prime factor different from the second
anchor is omitted strictly above the first cutoff. This works even when
the target prime is not either source prime. -/
theorem twoPrime_semantic_omit_divisor_first (p q r : Nat)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hqr : q≠r)
    (m : Nat) (hm : 0<m) (hdiv : r∣m)
    {s t b : ℝ} (hs : 0<s) (hbs : b≤s)
    {a d : Nat} (hd : 0<d) (had : a<d) (hlarge : s<rate a d) :
    ∃ G : GuardedSeed,Satisfies (hull G) (closedTwoPrime p q s t b) ∧
      ∃ n : NEnv (hull G),∃ ss : SEnv (hull G),
        ¬Holds (hull G) n ss (universalClose (guardedNativeGrant a d m)) := by
  obtain ⟨c,e,hc,he,hce,hlo,hhi⟩ := exists_rate_between hs.le hlarge (rate_proper hd had).le
  have hs1 : s≤1 := (hlarge.trans (rate_proper hd had)).le
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed q r hqr hc he hd ((rate_lt_iff he hd).mp hhi) had
  have hr := (Fact.out : r.Prime).pos
  let n := targetEnv G (c*d+2*a*e) (3*e*d) r
  let ss : SEnv (hull G) := fun _=>inputStr G
  have homit := actual_omit_guardedModGrant G a d (c*d+2*a*e) (3*e*d) r hr hL hhost hguard hfail
  refine ⟨G,actual_twoPrime_upperAug_model p q hs hs1 hbs he hlo.le _ hsource,n,ss,?_⟩
  intro H
  have hw := universalClose_elim (hull G) (guardedNativeGrant a d m) n n ss ss H
  apply homit
  intro hg
  exact mod_project_at _ (actual_satisfies_V0 G) m r hm hr hdiv _ _
    ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp (hw hg))

theorem closedTwoPrime_models_swap (M : Model) (p q : Nat) (s t b : ℝ) :
    Satisfies M (closedTwoPrime p q s t b) ↔ Satisfies M (closedTwoPrime q p t s b) := by
  rw [closedTwoPrime,closedTwoPrime,closedSeed_models_iff,closedSeed_models_iff]
  constructor <;> intro H z hz n ss
  · exact H z ((twoPrimeCut_swap p q s t b z).mpr hz) n ss
  · exact H z ((twoPrimeCut_swap p q s t b z).mp hz) n ss

/-- A target modulus with an exterior prime factor is not a semantic
consequence above the smaller modular cutoff. The possible intermediate
gain between the explicit general baseline and that cutoff is unresolved. -/
theorem twoPrime_external_mod_upper (p q r : Nat)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpr : p≠r) (hqr : q≠r)
    (m : Nat) (hm : 0<m) (hdiv : r∣m)
    {s t b : ℝ} (hs : 0<s) (ht : 0<t) (hbs : b≤s) (hbt : b≤t)
    {a d : Nat} (hd : 0<d) (had : a<d) (hlarge : min s t<rate a d) :
    ¬semanticClosed (closedTwoPrime p q s t b)
      (universalClose (guardedNativeGrant a d m)) := by
  intro H
  rcases le_total s t with h|h
  · rw [min_eq_left h] at hlarge
    obtain ⟨G,HM,n,ss,hnot⟩ :=
      twoPrime_semantic_omit_divisor_first p q r hqr m hm hdiv hs hbs hd had hlarge
    exact hnot (H.2 (hull G) HM n ss)
  · rw [min_eq_right h] at hlarge
    obtain ⟨G,HM,n,ss,hnot⟩ :=
      twoPrime_semantic_omit_divisor_first q p r hpr m hm hdiv ht hbt hd had hlarge
    have HM' := (closedTwoPrime_models_swap (hull G) p q s t b).mpr HM
    exact hnot (H.2 (hull G) HM' n ss)

/-- All fixed legal-code grants below b are present in the closed source.
Thus all fixed positive moduli below b, including mixed composites,
follow by the actual same-scale physical scanner theorem. -/
theorem twoPrime_semantic_mod_below_baseline (p q m : Nat) (hm : 0<m)
    {s t b : ℝ} {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d)
    (hcut : rate a d<b) :
    semanticClosed (closedTwoPrime p q s t b) (universalClose (guardedNativeGrant a d m)) := by
  refine ⟨universalClose_closed _,?_⟩
  intro M H
  have HO := (closedSeed_models_iff M (twoPrimeCut p q s t b)).mp H
  have HV : Satisfies M V0.Axiom := fun z hz=>HO z (Or.inl hz)
  have hfixed : ∀ n : NEnv M,∀ ss : SEnv M,
      Holds M n ss (fixedPrefixGrant a d (markedCode m) (modCode m)) :=
    HO _ (Or.inr (Or.inr (Or.inr ⟨a,d,_,_,ha,hd,had,hcut,modCode_valid m hm,rfl⟩)))
  have h := actual_fixed_to_guarded M HV m a d hm ha hfixed
  have hT : Satisfies M (fun z : FullFormula=>z=guardedNativeGrant a d m) := by
    intro z hz n ss
    subst z
    exact h n ss
  exact closedSeed_satisfies M _ hT _ ⟨_,rfl,rfl⟩

/-- Actual semantic general-schema upper bound: if every fixed legal
native prefix grant at a/d follows in every model, its rate cannot be
strictly above the smaller modular cutoff. This is not the stronger
open boundary or no-synergy theorem. -/
theorem twoPrime_semantic_fixed_schema_bound (p q : Nat)
    [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (ht : 0<t) (hbs : b≤s) (hbt : b≤t)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d)
    (H : ∀ E C,parseMarked .search E=some C →
      semanticClosed (closedTwoPrime p q s t b) (universalClose (fixedPrefixGrant a d E C))) :
    rate a d≤min s t := by
  have allMod (m : Nat) (hm : 0<m) :
      semanticClosed (closedTwoPrime p q s t b) (universalClose (guardedNativeGrant a d m)) := by
    refine ⟨universalClose_closed _,?_⟩
    intro M HM
    have HO := (closedSeed_models_iff M (twoPrimeCut p q s t b)).mp HM
    have HV : Satisfies M V0.Axiom := fun z hz=>HO z (Or.inl hz)
    have hf : ∀ n : NEnv M,∀ ss : SEnv M,
        Holds M n ss (fixedPrefixGrant a d (markedCode m) (modCode m)) := by
      intro n ss
      have hc := (H _ _ (modCode_valid m hm)).2 M HM n ss
      exact universalClose_elim M _ n n ss ss hc
    have h := actual_fixed_to_guarded M HV m a d hm ha hf
    have hT : Satisfies M (fun z : FullFormula=>z=guardedNativeGrant a d m) := by
      intro z hz n ss
      subst z
      exact h n ss
    exact closedSeed_satisfies M _ hT _ ⟨_,rfl,rfl⟩
  apply le_min
  · by_contra! hbad
    obtain ⟨G,HM,n,ss,hnot⟩ :=
      twoPrime_semantic_omit_divisor_first p q p (Ne.symm hpq) p
        (Fact.out : p.Prime).pos (dvd_refl p) hs hbs hd had hbad
    exact hnot ((allMod p (Fact.out : p.Prime).pos).2 (hull G) HM n ss)
  · by_contra! hbad
    obtain ⟨G,HM,n,ss,hnot⟩ :=
      twoPrime_semantic_omit_divisor_first q p q hpq q
        (Fact.out : q.Prime).pos (dvd_refl q) ht hbt hd had hbad
    have HM' := (closedTwoPrime_models_swap (hull G) p q s t b).mpr HM
    exact hnot ((allMod q (Fact.out : q.Prime).pos).2 (hull G) HM' n ss)

#print axioms actual_twoPrime_upperAug_model
#print axioms twoPrime_semantic_omit_divisor_first
#print axioms closedTwoPrime_models_swap
#print axioms twoPrime_external_mod_upper
#print axioms twoPrime_semantic_mod_below_baseline
#print axioms twoPrime_semantic_fixed_schema_bound
end
end ATG.GuardedResourcePrograms
