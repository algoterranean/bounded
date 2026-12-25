import GuardedOriginalUpperStrict

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open ATGPaperIIIModNative Filter PaperI.NativeFormula PaperI.Native
noncomputable section

/-- Two actual independently specified resources: a p-power guarded family
and the all-fixed-code guarded family, with the common true-bounded base. -/
def rationalK (p a d b e : Nat) (f : FullFormula) : Prop :=
  lowerTheory p a d f ∨ ∃ E C,parseMarked .search E=some C ∧ f=fixedPrefixGrant b e E C

theorem rationalK_mono (p : Nat) {a d b e c f g h : Nat}
    (hd : 0<d) (he : 0<e) (hac : a*f≤c*d) (hbg : b*h≤g*e)
    (z : FullFormula) (hz : Provable (rationalK p a d b e) z) :
    Provable (rationalK p c f g h) z := by
  apply derives_replace _ hz
  intro z hz
  rcases hz with hl|⟨E,C,hcode,rfl⟩
  · apply derives_mono (fun z hz=>Or.inl hz)
    exact lower_deductive_mono p hd hac z (.axiomOf hl)
  · apply guarded_axiom_transport (rationalK p c f g h) (fixedPrefixAnte b e E)
      (fixedPrefixAnte g h E) (.someS (.bounded (fixedPrefixCheck C)))
    · apply Derives.axiomOf
      refine Or.inl (Or.inr (Or.inl ⟨_,rfl,?_⟩))
      intro n s hh
      change Eval listModel n s (pureGuard cnExp b e) ∧ _ at hh
      change Eval listModel n s (pureGuard cnExp g h) ∧ _
      exact ⟨guard_truth_mono he hbg n s hh.1,hh.2⟩
    · exact .axiomOf (Or.inr ⟨E,C,hcode,rfl⟩)

theorem rationalK_into_upper (p a d b e : Nat) (z : FullFormula)
    (hz : Provable (rationalK p a d b e) z) : Provable (upperSource p b e) z := by
  apply derives_replace _ hz
  intro z hz
  rcases hz with (hv|ht|⟨k,rfl⟩)|⟨E,C,hcode,rfl⟩
  · exact .axiomOf (Or.inl hv)
  · exact .axiomOf (Or.inr (Or.inl ht))
  · apply Derives.impI
    exact .axiomOf (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))
  · exact .axiomOf (Or.inr (Or.inr (Or.inr ⟨E,C,hcode,rfl⟩)))

theorem cap_mono (G : GuardedSeed) {a d b e : Nat} (hd : 0<d) (hab : a*e≤b*d)
    (hcap : CapAdequate G b e) : CapAdequate G a d := by
  intro r x
  apply (hcap r x).mono
  intro i hi hg
  by_cases hx : nr G x i=0
  · have hr := hg.1
    omega
  · exact hi (guard_monotone (Nat.pos_of_ne_zero hx) hd hab hg)

theorem rationalK_omit_mod (p : Nat) [Fact p.Prime] {a d b e c f : Nat}
    (ha : 0<a) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hba : b*d≤a*e) (hac : a*f<c*d) (hc : c<f) :
    ¬Provable (rationalK p a d b e) (guardedNativeGrant c f p) := by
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
  apply countermodel_nonproof _ hmodel (targetEnv G B L p) (fun _=>inputStr G)
  intro hm
  apply homit
  intro hg
  exact (nativeOnly_iff _ (actual_satisfies_V0 G) p hp _ _).mp (hm hg)

theorem rationalK_omit_fixed (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e g h : Nat} (hb : 0<b) (he : 0<e) (hh : 0<h)
    (hbg : b*h<g*e) (hg : g<h) :
    ¬Provable (rationalK p a d b e) (fixedPrefixGrant g h (markedCode q) (modCode q)) :=
  fun hh' => (upperSource_strict p q hpq hb he hh hbg hg).2.1 (rationalK_into_upper _ _ _ _ _ _ hh')

theorem rationalK_order (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e c f g h : Nat} (ha : 0<a) (hd : 0<d) (hb : 0<b) (he : 0<e)
    (hc : 0<c) (hf : 0<f) (hg : 0<g) (hh : 0<h) (had : a<d) (hcf : c<f) (hgh : g<h)
    (hba : b*d≤a*e) (hgc : g*f≤c*h) :
    (∀ z,Provable (rationalK p a d b e) z → Provable (rationalK p c f g h) z) ↔
    a*f≤c*d ∧ b*h≤g*e := by
  constructor
  · intro hi
    constructor
    · by_contra! hbad
      have hax : Provable (rationalK p a d b e) (guardedNativeGrant a d p) :=
        .axiomOf (Or.inl (Or.inr (Or.inr ⟨0,by simp⟩)))
      exact rationalK_omit_mod p hc hf hh hd hgc hbad had (hi _ hax)
    · by_contra! hbad
      have hbe : b<e := by
        by_contra! h
        have hm := Nat.mul_le_mul_right d h
        have hn := Nat.mul_lt_mul_of_pos_right had he
        nlinarith
      have hax : Provable (rationalK p a d b e) (fixedPrefixGrant b e (markedCode q) (modCode q)) :=
        .axiomOf (Or.inr ⟨_,_,modCode_valid q (Fact.out : q.Prime).pos,rfl⟩)
      exact rationalK_omit_fixed p q hpq hg hh he hbad hbe (hi _ hax)
  · rintro ⟨ha',hb'⟩
    exact rationalK_mono p hd he ha' hb'

#print axioms rationalK_mono
#print axioms rationalK_into_upper
#print axioms cap_mono
#print axioms rationalK_omit_mod
#print axioms rationalK_omit_fixed
#print axioms rationalK_order
end
end ATG.GuardedResourcePrograms
