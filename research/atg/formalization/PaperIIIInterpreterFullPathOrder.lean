import PaperIIIInterpreterPrimePathCardinality
import PaperIIIPathRateArithmetic

namespace ATGPaperIIIInterpreterPrimePathCardinality
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIInterpreterSchedule ATGPaperIIIInterpreterGrant
open ATGPaperIIIInterpreterSyntacticChain ATGPaperIIIInterpreterModularStages
open ATGPaperIIIInterpreterFullPrimeChain ATGPaperIIIInterpreterCrossPlacement
noncomputable section

theorem primePath_low (p:Nat) (t:ℚ) (h0:0<t) (hmid:t<1/2) :
    primePath p t=modLower p (2*t).num.toNat (2*t).den := by
  rw [primePath,if_neg (not_le_of_gt h0),if_pos hmid]

theorem primePath_high (p:Nat) (t:ℚ) (hmid:1/2<t) (h1:t<1) :
    primePath p t=modUpper p (2*t-1).num.toNat (2*t-1).den := by
  have h0:0<t:=by linarith
  rw [primePath,if_neg (not_le_of_gt h0),if_neg (not_lt_of_ge hmid.le),if_neg (ne_of_gt hmid),if_pos h1]

theorem primePath_base_anchor_strict (p:Nat) [Fact p.Prime] :
    ProofStrict V0.Axiom (modAnchor p) :=
  strict_compose (lower_strict_base p (a:=1) (d:=1) (by decide) (by decide) (by decide))
    (anchor_contains_lower p 1 1)

theorem primePath_anchor_top_strict (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    ProofStrict (modAnchor p) TV0Axiom := by
  have h:=anchor_strict_upper p q hpq (a:=1) (d:=1) (by decide) (by decide) (by decide)
  exact ⟨fun z hz=>(B_one_upper_endpoint p (Fact.out : p.Prime).pos z).mp (h.1 z hz),
    fun H=>h.2 (fun z hz=>H z ((B_one_upper_endpoint p (Fact.out : p.Prime).pos z).mp hz))⟩

/-- Combined rational path order, not merely separate half-chain orders:
    every increasing pair in the closed unit interval is a strict
    inclusion of the literal deductive theories on the SAME path. -/
theorem primePath_strict (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℚ} (hs:0≤s) (hst:s<t) (ht:t≤1) :
    ProofStrict (primePath p s) (primePath p t) := by
  have ht0:0<t:=hs.trans_lt hst
  have hs1:s<1:=hst.trans_le ht
  by_cases hs0:s=0
  · subst s
    rw [primePath_zero]
    rcases lt_trichotomy t (1/2) with hlt|heq|hgt
    · rw [primePath_low p t ht0 hlt]
      exact lower_strict_base p (rat_num_pos _ (by linarith)) (2*t).den_pos
        (rat_num_lt_den _ (by linarith) (by linarith)).le
    · subst t
      rw [primePath_mid]
      exact primePath_base_anchor_strict p
    · rcases lt_or_eq_of_le ht with ht1|ht1
      · rw [primePath_high p t hgt ht1]
        exact strict_precompose (primePath_base_anchor_strict p).1
          (anchor_strict_upper p q hpq (rat_num_pos _ (by linarith)) (2*t-1).den_pos
            (rat_num_lt_den _ (by linarith) (by linarith)).le)
      · subst t
        rw [primePath_one]
        exact strict_compose (primePath_base_anchor_strict p) (primePath_anchor_top_strict p q hpq).1
  have hspos:0<s:=lt_of_le_of_ne hs (Ne.symm hs0)
  rcases lt_or_eq_of_le ht with ht1|ht1
  · rcases lt_trichotomy t (1/2) with hlt|heq|hgt
    · have hslow:s<1/2:=hst.trans hlt
      rw [primePath_low p s hspos hslow,primePath_low p t ht0 hlt]
      exact lower_strict_syntax p (rat_num_pos _ (by linarith)) (2*s).den_pos (2*t).den_pos
        (rat_cross_lt _ _ (by linarith) (by linarith) (by linarith))
        (rat_num_lt_den _ (by linarith) (by linarith)).le
    · subst t
      rw [primePath_low p s hspos hst,primePath_mid]
      exact lower_strict_anchor p (rat_num_pos _ (by linarith)) (2*s).den_pos
        (rat_num_lt_den _ (by linarith) (by linarith))
    · rw [primePath_high p t hgt ht1]
      rcases lt_trichotomy s (1/2) with hslow|hsmed|hshigh
      · rw [primePath_low p s hspos hslow]
        exact lower_upper_strict p q hpq (rat_num_pos _ (by linarith)) (2*t-1).den_pos
          (rat_num_lt_den _ (by linarith) (by linarith)).le
      · subst s
        rw [primePath_mid]
        exact anchor_strict_upper p q hpq (rat_num_pos _ (by linarith)) (2*t-1).den_pos
          (rat_num_lt_den _ (by linarith) (by linarith)).le
      · rw [primePath_high p s hshigh hs1]
        exact upper_strict_syntax p q hpq (rat_num_pos _ (by linarith)) (2*s-1).den_pos
          (2*t-1).den_pos (rat_cross_lt _ _ (by linarith) (by linarith) (by linarith))
          (rat_num_lt_den _ (by linarith) (by linarith)).le
  · subst t
    rw [primePath_one]
    rcases lt_trichotomy s (1/2) with hslow|hsmed|hshigh
    · rw [primePath_low p s hspos hslow]
      exact strict_precompose (anchor_contains_lower p _ _) (primePath_anchor_top_strict p q hpq)
    · subst s
      rw [primePath_mid]
      exact primePath_anchor_top_strict p q hpq
    · rw [primePath_high p s hshigh hst]
      exact upper_strict_top p q hpq (rat_num_pos _ (by linarith)) (2*s-1).den_pos
        (rat_num_lt_den _ (by linarith) (by linarith))

theorem primePath_order_iff (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℚ} (hs:0≤s) (hs1:s≤1) (ht:0≤t) (ht1:t≤1) :
    ProofIncl (primePath p s) (primePath p t) ↔ s≤t := by
  constructor
  · intro H
    by_contra! h
    exact (primePath_strict p q hpq ht h hs1).2 H
  · intro h
    rcases lt_or_eq_of_le h with hlt|heq
    · exact (primePath_strict p q hpq hs hlt ht1).1
    · subst t
      exact fun _ hz=>hz

theorem primePath_dense (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t:ℚ} (hs:0≤s) (hst:s<t) (ht:t≤1) :
    ∃ u:ℚ,s<u ∧ u<t ∧ ProofStrict (primePath p s) (primePath p u) ∧
      ProofStrict (primePath p u) (primePath p t) := by
  let u:ℚ:=(s+t)/2
  have hsu:s<u:=by dsimp [u];linarith
  have hut:u<t:=by dsimp [u];linarith
  exact ⟨u,hsu,hut,primePath_strict p q hpq hs hsu (hut.le.trans ht),
    primePath_strict p q hpq (hs.trans hsu.le) hut ht⟩

end
end ATGPaperIIIInterpreterPrimePathCardinality

#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_low
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_high
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_base_anchor_strict
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_anchor_top_strict
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_strict
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_order_iff
#print axioms ATGPaperIIIInterpreterPrimePathCardinality.primePath_dense
