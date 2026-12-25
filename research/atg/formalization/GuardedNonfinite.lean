import GuardedEffectivityCardinality

set_option maxHeartbeats 2000000
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

theorem finiteMixedProofs_into_upper (p q : Nat) [Fact p.Prime]
    {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    (L : List FullFormula)
    (hL : ∀ z∈L,Provable (twoPrimeCut p q s t b) z) :
    ∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s ∧
      ∀ z∈L,Provable (upperAug q a d) z := by
  induction L with
  | nil =>
    obtain ⟨a,d,ha,hd,had,_,hr⟩ := exists_rate_between (x:=0) le_rfl hs hs1
    exact ⟨a,d,ha,hd,had,hr,by simp⟩
  | cons z L ih =>
    obtain ⟨a,d,ha,hd,had,hr,hz⟩ :=
      twoPrime_proof_into_upperAug p q hs hs1 hb z (hL z (by simp))
    obtain ⟨c,e,hc,he,hce,hr',hrest⟩ := ih (fun w hw=>hL w (by simp [hw]))
    by_cases hh : rate a d≤rate c e
    · refine ⟨c,e,hc,he,hce,hr',?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact upperAug_mono q hd ((rate_le_iff hd he).mp hh) _ hz
      · exact hrest _ hw
    · refine ⟨a,d,ha,hd,had,hr,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hz
      · exact upperAug_mono q he ((rate_le_iff he hd).mp (le_of_not_ge hh)) _ (hrest _ hw)

/-- Arbitrary finite closed extension of the closed weak arithmetic
    base, not restricted to native resource axioms. -/
def finiteExtension (L : List FullFormula) : Theory :=
  fun z=>closedSeed V0.Axiom z ∨ z∈L

/-- NO finite collection of arbitrary closed axioms over V0 can present
    a positive strict real mixed-prime cut's closed consequence theory.
    The obstruction is a larger rational probe below its original cut. -/
theorem mixedClosed_not_finitely_axiomatized (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    (L : List FullFormula) (hclosed : ∀ z∈L,fullScoped 0 0 z) :
    ¬(closedTwoPrimeConsequences p q s t b=syntacticClosed (finiteExtension L)) := by
  intro heq
  have hL : ∀ z∈L,Provable (twoPrimeCut p q s t b) z := by
    intro z hz
    have hz' : syntacticClosed (finiteExtension L) z :=
      ⟨hclosed z hz,.axiomOf (Or.inr hz)⟩
    have hz'' : closedTwoPrimeConsequences p q s t b z := by rwa [heq]
    exact closedSeed_into_open hz''.2
  obtain ⟨a,d,ha,hd,had,hr,hproof⟩ := finiteMixedProofs_into_upper p q hs hs1 hb L hL
  obtain ⟨e,f,he,hf,hef,hlo,hhi⟩ := exists_rate_between (rate_pos ha hd).le hr hs1
  let z := universalClose (guardedNativeGrant e f p)
  have hz : closedTwoPrimeConsequences p q s t b z := by
    refine ⟨universalClose_closed _,?_⟩
    change Provable (closedTwoPrime p q s t b) (universalClose (guardedNativeGrant e f p))
    exact .axiomOf ⟨_,Or.inr (Or.inl ⟨e,f,0,he,hf,hef,hhi,by simp only [Nat.zero_add,pow_one]⟩),rfl⟩
  have hz' : syntacticClosed (finiteExtension L) z := by rwa [←heq]
  have hupper : Provable (upperAug q a d) z := by
    apply derives_replace _ hz'.2
    rintro w (⟨v,hv,rfl⟩|hw)
    · exact universalClose_provable v (.axiomOf (Or.inl (Or.inl hv)))
    · exact hproof w hw
  have hp := (Fact.out : p.Prime).pos
  exact upperAug_omit_closed_opposite_divisor q p (Ne.symm hpq) p hp (dvd_refl p)
    ha hd hf ((rate_lt_iff hd hf).mp hlo) hef hupper

theorem mixedPareto_not_finitely_axiomatized (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (x : ParetoParameter) (L : List FullFormula)
    (hclosed : ∀ z∈L,fullScoped 0 0 z) :
    ¬(closedMixedPareto p q x=syntacticClosed (finiteExtension L)) := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  exact mixedClosed_not_finitely_axiomatized p q hpq (by linarith : 0<1-x.val)
    (by linarith) (by linarith) L hclosed

#print axioms finiteMixedProofs_into_upper
#print axioms mixedClosed_not_finitely_axiomatized
#print axioms mixedPareto_not_finitely_axiomatized
end
end ATG.GuardedResourcePrograms
