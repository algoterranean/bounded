import GuardedClosedSentence

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open ATGPaperIIIModSyntax ATGPaperIIIModEntail ATGPaperIIIV0Mod ATGPaperIIIModNative
open Filter PaperI.NativeFormula PaperI.Native
noncomputable section

theorem rationalK_omit_closed_divisor (p : Nat) [Fact p.Prime] (m : Nat) (hm : 0<m) (hdiv : p∣m) {a d b e c f : Nat}
    (ha : 0<a) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hba : b*d≤a*e) (hac : a*f<c*d) (hc : c<f) :
    ¬Provable (rationalK p a d b e) (universalClose (guardedNativeGrant c f m)) := by
  have hp := (Fact.out : p.Prime).pos
  let A₀:=3*a*f
  let A:=2*a*f+c*d
  let B:=a*f+2*c*d
  let L:=3*d*f
  obtain ⟨hA₀,hA₀A,hAB,hBL,hscale,hBR⟩:=triple_ratio_scales ha hd hf hac hc
  have hL : 0<L := by omega
  have had : a≤d := by
    have hm := Nat.mul_lt_mul_of_pos_right hc hd
    by_contra! hbad
    have h := Nat.mul_le_mul_right f (Nat.le_of_lt hbad)
    have h' : d*f≤a*f := by simpa [Nat.mul_comm] using h
    have hm' : c*d<d*f := by simpa [Nat.mul_comm] using hm
    omega
  obtain ⟨hcap₀,hguard,X,hX,_,hfail⟩:=concrete_pure_rational_guarded_seed p 2 ha hd hf hac hc
  let G : GuardedSeed := ⟨2,fun i=>2^((i+1)^L),hostCap A L,X,hX,false⟩
  have hcap : AffineCapAdequate G a d 24 :=
    rational_affine_cap G a d A₀ A L 24 hd had hscale hA₀A hL (fun _=>rfl) rfl
  have hcapG : CapAdequate G a d := by
    intro r x
    apply (hcap r x).mono
    intro i hi hg
    have hh := hi hg
    omega
  have hbcap := cap_mono G he hba hcapG
  have hmodel : Satisfies (hull G) (rationalK p a d b e) := by
    intro z hz n s
    rcases hz with (hV|⟨φ,rfl,ht⟩|⟨k,rfl⟩)|⟨E,C,hcode,rfl⟩
    · exact actual_satisfies_V0 G _ hV n s
    · exact actual_trueBounded G φ ht n s
    · intro hg
      exact (nativeOnly_iff _ (actual_satisfies_V0 G) _ (Nat.pow_pos hp) n s).mpr
        (actual_guardedModGrant G a d _ (Nat.pow_pos hp) hcap n s hg)
    · exact actual_fixedPrefixGrant G b e hbcap E C hcode n s
  have homit := actual_omit_guardedModGrant G c f B L p hp hL (fun _=>rfl) hguard
    (fun t ht=>hfail t (ht rfl))
  apply universalClose_countermodel _ hmodel (targetEnv G B L p) (fun _=>inputStr G)
  intro hh
  apply homit
  intro hg
  exact mod_project_at _ (actual_satisfies_V0 G) m p hm hp hdiv _ _
    ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp (hh hg))


theorem upperSource_omit_closed_fixed (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (upperSource p a d) (universalClose (fixedPrefixGrant b e (markedCode q) (modCode q))) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  have hbpos : 0<b := by
    by_contra! hh
    have hb0 : b=0 := by omega
    rw [hb0,zero_mul] at hab
    omega
  obtain ⟨K,hK,hscale⟩ := exists_padding_constant (i:=b) (j:=e) (D:=4) hbpos
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  have hL : 0<L := by dsimp [L]; positivity
  obtain ⟨hcap,hguard,X,hlen,_,hfail⟩ := concrete_rational_guarded_seed p q hpq ha hd he hab hb
  let G : GuardedSeed := ⟨p,fun i=>2^((i+1)^L),hostCap A L,X,hlen,true⟩
  have hcapG : CapAdequate G a d := by
    intro r x
    obtain ⟨D,hD⟩ := all_host_bound G x
    apply (hcap D).mono
    intro i hi hg
    exact hi (nr G r i) (nr G x i) (ATG.CoordinateResourcePrograms.bound_getN (hD i)) hg
  have hsource := actual_upper_source G rfl hp a d hcapG
  apply universalClose_countermodel _ hsource (fixedEnv G B L q K) (fixedSEnv G B L q)
  exact actual_omit_fixedScanner G b e B L q K hq hL hK hscale (fun _=>rfl)
    hguard (fun t _=>hfail t)


/-- Actual closed axiom presentation obtained by computably binding every
    free parameter of each bare literal resource grant. -/
def closedSeed (T : Theory) : Theory :=
  fun z=>∃ w,T w ∧ z=universalClose w

theorem closedSeed_axioms_closed (T : Theory) (z : FullFormula) (hz : closedSeed T z) :
    fullScoped 0 0 z := by
  obtain ⟨w,_,rfl⟩ := hz
  exact universalClose_closed w

theorem closedSeed_into_open {T : Theory} {z : FullFormula} (h : Provable (closedSeed T) z) :
    Provable T z := by
  apply derives_replace _ h
  rintro w ⟨v,hv,rfl⟩
  exact universalClose_provable v (.axiomOf hv)

theorem closedSeed_standard (T : Theory) (hT : Satisfies stdCanonical T) :
    Satisfies stdCanonical (closedSeed T) := by
  intro z hz n s
  obtain ⟨v,hv,rfl⟩ := hz
  exact sound (universalClose_provable v (.axiomOf hv)) stdCanonical hT n s
    (by simp [ContextHolds])

def closedResourceTheory (p : Nat) (s t : ℝ) : Theory := closedSeed (bareRealCut p s t)

theorem closedResource_mod_spectrum (p : Nat) [Fact p.Prime] (k : Nat) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (closedResourceTheory p s t) (universalClose (guardedNativeGrant a d (p^(k+1)))) ↔ rate a d<s := by
  constructor
  · intro h
    by_contra! hbad
    have h' := bareRealCut_into_enriched p ht hst hs _ (closedSeed_into_open h)
    obtain ⟨u,hu₁,hu₂,hu⟩ := realCut_finiteProof p ht hst hs _ h'
    have hp := (Fact.out : p.Prime).pos
    exact rationalK_omit_closed_divisor p _ (Nat.pow_pos hp)
      (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
      u.ha u.hd u.he hd u.hba ((rate_lt_iff u.hd hd).mp (hu₁.trans_le hbad)) had hu
  · intro h
    exact .axiomOf ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩),rfl⟩

theorem closedResource_fixed_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (closedResourceTheory p s t) (universalClose (fixedPrefixGrant a d (markedCode q) (modCode q))) ↔ rate a d<t := by
  constructor
  · intro h
    by_contra! hbad
    have h' := bareRealCut_into_enriched p ht hst hs _ (closedSeed_into_open h)
    obtain ⟨u,hu₁,hu₂,hu⟩ := realCut_finiteProof p ht hst hs _ h'
    exact upperSource_omit_closed_fixed p q hpq u.hb u.he hd
      ((rate_lt_iff u.he hd).mp (hu₂.trans_le hbad)) had (rationalK_into_upper _ _ _ _ _ _ hu)
  · intro h
    exact .axiomOf ⟨_,Or.inr (Or.inr ⟨a,d,_,_,ha,hd,had,h,modCode_valid q (Fact.out : q.Prime).pos,rfl⟩),rfl⟩

/-- Consequence sets restricted to actually closed sentences. -/
def closedResourceConsequences (p : Nat) (s t : ℝ) : Theory :=
  fun z=>fullScoped 0 0 z ∧ Provable (closedResourceTheory p s t) z

theorem closedResource_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T : ℝ} (ht : 0<t) (hst : t≤s) (hs : s<1)
    (hT : 0<T) (hST : T≤S) (hS : S<1) :
    (∀ z,closedResourceConsequences p s t z → closedResourceConsequences p S T z) ↔ s≤S ∧ t≤T := by
  constructor
  · intro H
    constructor
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between (hT.trans_le hST).le hbad hs.le
      have hf := (closedResource_mod_spectrum p 0 ht hst hs ha hd had).mpr hr
      have hg := (H _ ⟨universalClose_closed _,hf⟩).2
      exact (not_lt_of_ge hl.le) ((closedResource_mod_spectrum p 0 hT hST hS ha hd had).mp hg)
    · by_contra! hbad
      obtain ⟨a,d,ha,hd,had,hl,hr⟩ := exists_rate_between hT.le hbad (hst.trans hs.le)
      have hf := (closedResource_fixed_spectrum p q hpq ht hst hs ha hd had).mpr hr
      have hg := (H _ ⟨universalClose_closed _,hf⟩).2
      exact (not_lt_of_ge hl.le) ((closedResource_fixed_spectrum p q hpq hT hST hS ha hd had).mp hg)
  · rintro ⟨h₁,h₂⟩ z ⟨hz,hproof⟩
    refine ⟨hz,derives_mono ?_ hproof⟩
    rintro w ⟨v,hv,rfl⟩
    refine ⟨v,?_,rfl⟩
    rcases hv with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h.trans_le h₁,rfl⟩)
    · exact Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h.trans_le h₂,hcode,rfl⟩)

def closedParetoTheory (p : Nat) (x : ParetoParameter) : Theory :=
  closedResourceConsequences p (1-x.val) x.val

theorem closedPareto_inclusion_eq (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (x y : ParetoParameter) :
    (∀ z,closedParetoTheory p x z→closedParetoTheory p y z) ↔ x=y := by
  have hx₁ : 0<x.val := x.property.1
  have hx₂ : x.val<1/3 := x.property.2
  have hy₁ : 0<y.val := y.property.1
  have hy₂ : y.val<1/3 := y.property.2
  change (∀ z,closedResourceConsequences p (1-x.val) x.val z→
    closedResourceConsequences p (1-y.val) y.val z) ↔ x=y
  rw [closedResource_order p q hpq hx₁ (by linarith) (by linarith) hy₁ (by linarith) (by linarith)]
  constructor
  · intro h
    apply Subtype.ext
    linarith [h.1,h.2]
  · intro h
    subst y
    exact ⟨le_rfl,le_rfl⟩

theorem closedPareto_injective (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Function.Injective (closedParetoTheory p) := by
  intro x y h
  apply (closedPareto_inclusion_eq p q hpq x y).mp
  intro z hz
  rwa [h] at hz

open scoped Cardinal
/-- The actual deductive sets of CLOSED sentences, from fully closed
    resource axiom presentations, form a continuum antichain. -/
theorem closedPareto_continuum (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q) :
    Cardinal.mk (Set.range (closedParetoTheory p))=Cardinal.continuum := by
  rw [Cardinal.mk_range_eq (closedParetoTheory p) (closedPareto_injective p q hpq)]
  exact Cardinal.mk_Ioo_real (by norm_num : (0:ℝ)<1/3)

theorem closedPareto_closed (p : Nat) (x : ParetoParameter) (z : FullFormula)
    (hz : fullScoped 0 0 z) (h : Provable (closedParetoTheory p x) z) :
    closedParetoTheory p x z :=
  ⟨hz,derives_replace (fun _ h=>h.2) h⟩

theorem closedPareto_consistent (p : Nat) [Fact p.Prime] (x : ParetoParameter) :
    ¬closedParetoTheory p x .falsum := by
  intro h
  have hm := closedSeed_standard _ (bareRealCut_standard p (1-x.val) x.val)
  exact sound h.2 stdCanonical hm (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩) (by simp [ContextHolds])

#print axioms rationalK_omit_closed_divisor
#print axioms upperSource_omit_closed_fixed
#print axioms closedSeed_axioms_closed
#print axioms closedSeed_into_open
#print axioms closedSeed_standard
#print axioms closedResource_mod_spectrum
#print axioms closedResource_fixed_spectrum
#print axioms closedResource_order
#print axioms closedPareto_inclusion_eq
#print axioms closedPareto_continuum
#print axioms closedPareto_closed
#print axioms closedPareto_consistent
end
end ATG.GuardedResourcePrograms
