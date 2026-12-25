import GuardedBaseEnumeration

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

/-- Even without invoking completeness or proof enumeration, an effective
    list of the canonical prime-only axioms computes the first cut. The
    stronger-probe test rules out accidental syntactic coincidences by
    relying on an actual semantic countermodel of the entire theory. -/
theorem primeOnly_enumeration_first_cut (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t : ℝ} (hs : 0<s) (hs1 : s≤1)
    (h : GodelEnumerable (primeOnlyClosed p q s t)) : CEParetoCut s := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun ad=>Nat.rfindOpt (semanticLargerSearch c p ad),
    Partrec.rfindOpt (semanticLargerSearch_prim c p).to_comp,?_⟩
  intro a d ha had
  have hd : 0<d := ha.trans had
  change (Nat.rfindOpt (semanticLargerSearch c p (a,d))).Dom ↔ rate a d<s
  rw [semanticLargerSearch_dom]
  constructor
  · rintro ⟨u,v,hu,huv,hlt,hprobe⟩
    have hv : 0<v := hu.trans huv
    by_contra! hbad
    have hstrict := hbad.trans_lt ((rate_lt_iff hd hv).mpr hlt)
    obtain ⟨G,hG,n,ss,hnot⟩ :=
      twoPrime_semantic_omit_first p q hpq (t:=t) hs hs.le hu hv huv hstrict
    have hmodel : Satisfies (hull G) (primeOnlyClosed p q s t) :=
      (primeOnly_models_iff (hull G) p q s t).mpr hG
    exact hnot (hmodel _ ((hc _).mpr hprobe) n ss)
  · intro h
    obtain ⟨u,v,hu,hv,huv,hlo,hhi⟩ := exists_rate_between (rate_pos ha hd).le h hs1
    have hax : primeOnlyClosed p q s t (universalClose (guardedNativeGrant u v p)) :=
      Or.inr (Or.inl ⟨u,v,hu,huv,hhi,rfl⟩)
    exact ⟨u,v,hu,huv,(rate_lt_iff hd hv).mp hlo,(hc _).mp hax⟩

theorem primeOnly_swap (p q : Nat) (s t : ℝ) :
    primeOnlyClosed p q s t=primeOnlyClosed q p t s := by
  funext z
  apply propext
  unfold primeOnlyClosed
  constructor <;> intro h <;> rcases h with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem primeOnly_enumeration_cuts (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t : ℝ} (hs : 0<s) (ht : 0<t) (hs1 : s≤1) (ht1 : t≤1)
    (h : GodelEnumerable (primeOnlyClosed p q s t)) : CEParetoCut s ∧ CEParetoCut t := by
  refine ⟨primeOnly_enumeration_first_cut p q hpq hs hs1 h,?_⟩
  rw [primeOnly_swap] at h
  exact primeOnly_enumeration_first_cut q p hpq.symm ht ht1 h

/-- A complete, unconditional characterization for the explicitly named
    canonical prime-only presentation. Its Gödel code list is c.e. iff
    the real Pareto parameter is computable. -/
theorem canonicalPareto_effective_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x : ParetoParameter) : 
    GodelEnumerable (primeOnlyClosed p q (1-x.val) x.val) ↔ ComputableParetoReal x.val := by
  have hx : 0<x.val := x.property.1
  have hx' : x.val<1/3 := x.property.2
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩:=primeOnly_enumeration_cuts p q hpq
      (by linarith : 0<1-x.val) hx (by linarith) (by linarith) h
    exact complementary_cuts_computable hx (by linarith) h₁ h₂
  · intro h
    obtain ⟨h₁,h₂⟩:=computable_complementary_cuts h
    exact primeOnly_godelEnumerable p q closedV0_godelEnumerable h₁ h₂

/-- Semantic alternate presentation iff, explicitly parameterized by the
    standard effective first-order consequence-enumeration principle.
    The forward construction itself does not use this principle. -/
theorem alternatePareto_effective_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x : ParetoParameter)
    (hFO : ∀ T : Theory,GodelEnumerable T→GodelEnumerable (semanticClosed T)) :
    (∃ T : Theory,GodelEnumerable T ∧ semanticClosed T=semanticMixedPareto p q x) ↔
      ComputableParetoReal x.val := by
  constructor
  · rintro ⟨T,he,hs⟩
    exact semanticPareto_effective_consequences_computable p q hpq x (hs ▸ hFO T he)
  · exact computablePareto_semantic_presentation p q x

#print axioms primeOnly_enumeration_first_cut
#print axioms primeOnly_swap
#print axioms primeOnly_enumeration_cuts
#print axioms canonicalPareto_effective_iff
#print axioms alternatePareto_effective_iff
end
end ATG.GuardedResourcePrograms
