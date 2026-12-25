import TV0ActualMod
import GuardedTwoPrimePowerSpectra

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIModTheory ATGPaperIIINativeOnly ATGPaperIIIV0Arith
noncomputable section

/-- With no general-program grants, all actual modular-axis axioms hold
    in EVERY model of the literal TV0 presentation. -/
theorem TV0_satisfies_twoPrimeZero (M : Model) (hTV : Satisfies M TV0Axiom)
    (p q : Nat) [Fact p.Prime] [Fact q.Prime] (s t : ℝ) :
    Satisfies M (twoPrimeCut p q s t 0) := by
  intro z hz n ss
  have HV : Satisfies M V0.Axiom := fun z hz n s=>hTV z (Or.inl hz) n s
  rcases hz with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
  · exact hTV _ (Or.inl hv) n ss
  · intro _
    exact TV0_satisfies_nativeOnly (basic_facts M HV ss) HV ss M hTV _ (Nat.pow_pos (Fact.out : p.Prime).pos) n ss
  · intro _
    exact TV0_satisfies_nativeOnly (basic_facts M HV ss) HV ss M hTV _ (Nat.pow_pos (Fact.out : q.Prime).pos) n ss
  · exact False.elim ((not_lt_of_ge (rate_pos ha hd).le) hr)

/-- Actual opposite-prime obstruction prevents an upperAug stage from
    proving the MCVP axiom, not merely a modular grant. -/
theorem upperAug_omit_MCVP (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (upperAug p a d) MCVP := by
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed p q hpq ha hd he hab hb
  have hq := (Fact.out : q.Prime).pos
  have homit := actual_omit_guardedModGrant G b e (a*e+2*b*d) (3*d*e) q hq hL hhost hguard hfail
  intro H
  have hTV : Satisfies (hull G) TV0Axiom := by
    intro z hz n s
    rcases hz with hz|rfl
    · exact actual_satisfies_V0 G z hz n s
    · exact sound H (hull G) hsource n s (by simp [ContextHolds])
  apply homit
  intro hg
  exact (nativeOnly_iff _ (actual_satisfies_V0 G) q hq _ _).mp
    (TV0_satisfies_nativeOnly (basic_facts (hull G) (actual_satisfies_V0 G) (fun _=>inputStr G))
      (actual_satisfies_V0 G) (fun _=>inputStr G) _ hTV q hq _ _)

/-- Proper mixed resource theories do not prove full MCVP even if their
    baseline fixed-code family is present. This is a syntactic nonproof. -/
theorem twoPrime_omit_MCVP (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (hs1 : s<1) (hb : b≤s) :
    ¬Provable (twoPrimeCut p q s t b) MCVP := by
  intro h
  obtain ⟨a,d,ha,hd,had,hr,hproof⟩ := twoPrime_proof_into_upperAug p q hs hs1.le hb _ h
  obtain ⟨e,f,he,hf,hef,hlo,hhi⟩ := exists_rate_between
    (rate_pos ha hd).le ((rate_proper hd had)) le_rfl
  exact upperAug_omit_MCVP q p (Ne.symm hpq) ha hd hf ((rate_lt_iff hd hf).mp hlo) hef hproof

#print axioms TV0_satisfies_twoPrimeZero
#print axioms upperAug_omit_MCVP
#print axioms twoPrime_omit_MCVP
end
end ATG.GuardedResourcePrograms
