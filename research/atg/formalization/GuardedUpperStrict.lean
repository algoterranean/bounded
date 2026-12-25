import GuardedLowerStrict

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open Filter PaperI.NativeFormula PaperI.Native
noncomputable section

/-- Explicitly adjoin all smaller guarded physical modular grants to the
already literal all-fixed-code source. Whether these are syntactically
redundant in the published general-interpreter presentation remains separate. -/
def upperAug (p a d : Nat) (f : FullFormula) : Prop :=
  upperSource p a d f ∨ ∃ m : Nat,0<m ∧ f=guardedNativeGrant a d m

theorem guarded_axiom_transport (T : Theory) (g g' : Formula) (z : FullFormula)
    (himp : Derives T [] (.bounded (.implies g g')))
    (hbig : Derives T [] (.implies (.bounded g') z)) :
    Derives T [] (.implies (.bounded g) z) := by
  have hleft : Derives T [.bounded g] (expand g) := .boundedUnfold (.hyp (by simp))
  have hi : Derives T [.bounded g] (.implies (expand g) (expand g')) :=
    .boundedUnfold (.weakening (by simp) himp)
  have hr : Derives T [.bounded g] (.bounded g') := .boundedFold (.impE hi hleft)
  exact .impI (.impE (.weakening (by simp) hbig) hr)

theorem upperAug_mono (p : Nat) {a d b e : Nat} (hd : 0<d) (hle : a*e≤b*d)
    (f : FullFormula) (hf : Provable (upperAug p a d) f) :
    Provable (upperAug p b e) f := by
  apply derives_replace _ hf
  intro z hz
  rcases hz with (hV|hT|hM|⟨E,C,hE,rfl⟩)|⟨m,hm,rfl⟩
  · exact .axiomOf (Or.inl (Or.inl hV))
  · exact .axiomOf (Or.inl (Or.inr (Or.inl hT)))
  · exact .axiomOf (Or.inl (Or.inr (Or.inr (Or.inl hM))))
  · apply guarded_axiom_transport (upperAug p b e) (fixedPrefixAnte a d E) (fixedPrefixAnte b e E) (.someS (.bounded (fixedPrefixCheck C)))
    · apply Derives.axiomOf
      refine Or.inl (Or.inr (Or.inl ⟨_,rfl,?_⟩))
      intro n s h
      change Eval listModel n s (pureGuard cnExp a d) ∧ _ at h
      change Eval listModel n s (pureGuard cnExp b e) ∧ _
      exact ⟨guard_truth_mono hd hle n s h.1,h.2⟩
    · exact .axiomOf (Or.inl (Or.inr (Or.inr (Or.inr ⟨E,C,hE,rfl⟩))))
  · apply guarded_axiom_transport (upperAug p b e) (pureGuard cnExp a d) (pureGuard cnExp b e) (nativeOnly m)
    · exact .axiomOf (Or.inl (Or.inr (Or.inl ⟨_,rfl,guard_truth_mono hd hle⟩)))
    · exact .axiomOf (Or.inr ⟨m,hm,rfl⟩)

theorem upperAug_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    (∀ f, Provable (upperAug p a d) f → Provable (upperAug p b e) f) ∧
    ¬Provable (upperAug p a d) (guardedNativeGrant b e q) ∧
    Provable (upperAug p b e) (guardedNativeGrant b e q) := by
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  let A₀:=3*a*e
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  obtain ⟨hA₀,hA₀A,hAB,hBL,hscale,hBR⟩:=triple_ratio_scales ha hd he hab hb
  have hL : 0<L := by omega
  have had : a≤d := by
    have hm := Nat.mul_lt_mul_of_pos_right hb hd
    by_contra! hbad
    have h := Nat.mul_le_mul_right e (Nat.le_of_lt hbad)
    have h' : d*e≤a*e := by simpa [Nat.mul_comm] using h
    have hm' : b*d<d*e := by simpa [Nat.mul_comm] using hm
    omega
  obtain ⟨hcap,hguard,X,hlen,_,hfail⟩ := concrete_rational_guarded_seed p q hpq ha hd he hab hb
  let G : GuardedSeed := ⟨p,fun i=>2^((i+1)^L),hostCap A L,X,hlen,true⟩
  have hcapG : CapAdequate G a d := by
    intro r x
    obtain ⟨D,hD⟩ := all_host_bound G x
    apply (hcap D).mono
    intro i hi hg
    exact hi (nr G r i) (nr G x i) (ATG.CoordinateResourcePrograms.bound_getN (hD i)) hg
  have haff : AffineCapAdequate G a d 24 :=
    rational_affine_cap G a d A₀ A L 24 hd had hscale hA₀A hL (fun _=>rfl) rfl
  have hsource : Satisfies (hull G) (upperAug p a d) := by
    intro f hf n s
    rcases hf with h|⟨m,hm,rfl⟩
    · exact actual_upper_source G rfl hp a d hcapG f h n s
    · intro hg
      exact (nativeOnly_iff _ (actual_satisfies_V0 G) m hm n s).mpr
        (actual_guardedModGrant G a d m hm haff n s hg)
  have homit := actual_omit_guardedModGrant G b e B L q hq hL (fun _=>rfl) hguard
    (fun t _=>hfail t)
  refine ⟨upperAug_mono p hd hab.le,?_,.axiomOf (Or.inr ⟨q,hq,rfl⟩)⟩
  apply countermodel_nonproof _ hsource (targetEnv G B L q) (fun _=>inputStr G)
  intro h
  apply homit
  intro hg
  exact (nativeOnly_iff _ (actual_satisfies_V0 G) q hq _ _).mp (h hg)

#print axioms guarded_axiom_transport
#print axioms upperAug_mono
#print axioms upperAug_strict
end
end ATG.GuardedResourcePrograms
