import GuardedTwoPrimePowerSpectra
import GuardedClosedAntichain

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.CanonicalStrings
open ATGPaperIIIModTheory ATGPaperIIINativeOnly
noncomputable section

theorem upperAug_omit_closed_opposite_divisor (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (m : Nat) (hm : 0<m) (hdiv : q∣m)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (upperAug p a d) (universalClose (guardedNativeGrant b e m)) := by
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed p q hpq ha hd he hab hb
  have hq := (Fact.out : q.Prime).pos
  have homit := actual_omit_guardedModGrant G b e (a*e+2*b*d) (3*d*e) q hq hL hhost hguard hfail
  apply universalClose_countermodel _ hsource (targetEnv G (a*e+2*b*d) (3*d*e) q) (fun _=>inputStr G)
  intro h
  apply homit
  intro hg
  exact mod_project_at _ (actual_satisfies_V0 G) m q hm hq hdiv _ _
    ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp (h hg))

/-- Both the axioms and the probed consequences are syntactically closed. -/
def closedTwoPrime (p q : Nat) (s t b : ℝ) : Theory :=
  closedSeed (twoPrimeCut p q s t b)

def closedTwoPrimeConsequences (p q : Nat) (s t b : ℝ) : Theory :=
  fun z=>fullScoped 0 0 z ∧ Provable (closedTwoPrime p q s t b) z

theorem closedTwoPrime_first_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (k : Nat) {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (closedTwoPrime p q s t b)
      (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<s := by
  constructor
  · intro hz
    by_contra! hbad
    obtain ⟨c,e,hc,he,hce,hr,hproof⟩ :=
      twoPrime_proof_into_upperAug p q hs hs1 hb _ (closedSeed_into_open hz)
    exact upperAug_omit_closed_opposite_divisor q p (Ne.symm hpq) _
      (Nat.pow_pos (Fact.out : p.Prime).pos)
      (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hc he hd
      ((rate_lt_iff he hd).mp (hr.trans_le hbad)) had hproof
  · intro h
    exact .axiomOf ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩),rfl⟩

theorem closedTwoPrime_second_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (k : Nat) {s t b : ℝ} (ht : 0<t) (ht1 : t≤1) (hb : b≤t)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (closedTwoPrime p q s t b)
      (universalClose (guardedNativeGrant a d (q^(k+1)))) ↔ rate a d<t := by
  constructor
  · intro hz
    by_contra! hbad
    have hz' := derives_mono (fun z hz=>(twoPrimeCut_swap p q s t b z).mp hz) (closedSeed_into_open hz)
    obtain ⟨c,e,hc,he,hce,hr,hproof⟩ :=
      twoPrime_proof_into_upperAug q p ht ht1 hb _ hz'
    exact upperAug_omit_closed_opposite_divisor p q hpq _
      (Nat.pow_pos (Fact.out : q.Prime).pos)
      (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hc he hd
      ((rate_lt_iff he hd).mp (hr.trans_le hbad)) had hproof
  · intro h
    exact .axiomOf ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩)),rfl⟩

theorem closedTwoPrime_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0<s) (ht : 0<t) (hS : 0<S) (hT : 0<T)
    (hs1 : s≤1) (ht1 : t≤1) (hS1 : S≤1) (hT1 : T≤1)
    (hbs : b≤s) (hbt : b≤t) (hbS : b≤S) (hbT : b≤T) :
    (∀ z,closedTwoPrimeConsequences p q s t b z → closedTwoPrimeConsequences p q S T b z) ↔ s≤S ∧ t≤T := by
  constructor
  · intro H
    constructor
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hS.le hbad hs1
      have hf := (closedTwoPrime_first_spectrum p q hpq 0 (t:=t) hs hs1 hbs ha hd had).mpr hhi
      have hg := (H _ ⟨universalClose_closed _,hf⟩).2
      exact (not_lt_of_ge hlo.le) ((closedTwoPrime_first_spectrum p q hpq 0 hS hS1 hbS ha hd had).mp hg)
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hlo,hhi⟩ := exists_rate_between hT.le hbad ht1
      have hf := (closedTwoPrime_second_spectrum p q hpq 0 (s:=s) ht ht1 hbt ha hd had).mpr hhi
      have hg := (H _ ⟨universalClose_closed _,hf⟩).2
      exact (not_lt_of_ge hlo.le) ((closedTwoPrime_second_spectrum p q hpq 0 hT hT1 hbT ha hd had).mp hg)
  · rintro ⟨h₁,h₂⟩ z ⟨hz,hproof⟩
    refine ⟨hz,derives_mono ?_ hproof⟩
    rintro w ⟨v,hv,rfl⟩
    refine ⟨v,?_,rfl⟩
    rcases hv with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₁,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₂,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩))

#print axioms upperAug_omit_closed_opposite_divisor
#print axioms closedTwoPrime_first_spectrum
#print axioms closedTwoPrime_second_spectrum
#print axioms closedTwoPrime_order
end
end ATG.GuardedResourcePrograms
