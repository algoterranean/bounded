import GuardedFixedOmission

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open ATGPaperIIIModNative Filter PaperI.NativeFormula PaperI.Native
noncomputable section

theorem upperSource_mono (p : Nat) {a d b e : Nat} (hd : 0<d) (hle : a*e≤b*d)
    (f : FullFormula) (hf : Provable (upperSource p a d) f) :
    Provable (upperSource p b e) f := by
  apply derives_replace _ hf
  intro z hz
  rcases hz with hV|hT|hM|⟨E,C,hE,rfl⟩
  · exact .axiomOf (Or.inl hV)
  · exact .axiomOf (Or.inr (Or.inl hT))
  · exact .axiomOf (Or.inr (Or.inr (Or.inl hM)))
  · apply guarded_axiom_transport (upperSource p b e) (fixedPrefixAnte a d E)
      (fixedPrefixAnte b e E) (.someS (.bounded (fixedPrefixCheck C)))
    · apply Derives.axiomOf
      refine Or.inr (Or.inl ⟨_,rfl,?_⟩)
      intro n s h
      change Eval listModel n s (pureGuard cnExp a d) ∧ _ at h
      change Eval listModel n s (pureGuard cnExp b e) ∧ _
      exact ⟨guard_truth_mono hd hle n s h.1,h.2⟩
    · exact .axiomOf (Or.inr (Or.inr (Or.inr ⟨E,C,hE,rfl⟩)))

/-- Strict deductive order of the original all-fixed-code upper theory.
The omitted formula is itself a fixed-code prefix axiom at the larger
scale. No additional specialized guarded axioms are adjoined. -/
theorem upperSource_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    (∀ f, Provable (upperSource p a d) f → Provable (upperSource p b e) f) ∧
    ¬Provable (upperSource p a d) (fixedPrefixGrant b e (markedCode q) (modCode q)) ∧
    Provable (upperSource p b e) (fixedPrefixGrant b e (markedCode q) (modCode q)) := by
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
  refine ⟨upperSource_mono p hd hab.le,?_,.axiomOf
    (Or.inr (Or.inr (Or.inr ⟨_,_,modCode_valid q hq,rfl⟩)))⟩
  apply countermodel_nonproof _ hsource (fixedEnv G B L q K) (fixedSEnv G B L q)
  exact actual_omit_fixedScanner G b e B L q K hq hL hK hscale (fun _=>rfl)
    hguard (fun t _=>hfail t)

#print axioms upperSource_mono
#print axioms upperSource_strict
end
end ATG.GuardedResourcePrograms
