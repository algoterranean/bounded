import GuardedBareParetoClosure

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open ATGPaperIIIModSyntax ATGPaperIIIModEntail ATGPaperIIIV0Mod ATGPaperIIIModNative
open Filter PaperI.NativeFormula PaperI.Native
noncomputable section

/-- A single supplied modular witness can be projected to its divisor at
    the SAME numeric and string environment in any actual bare V0 model. -/
theorem mod_project_at (M : Model) (HV : Satisfies M V0.Axiom) (m d : Nat)
    (hm : 0<m) (hd : 0<d) (hdvd : d∣m) (n : NEnv M) (s : SEnv M)
    (H : Holds M n s (MOD m)) : Holds M n s (MOD d) := by
  let X := s 0
  obtain ⟨Z,hZ⟩ := H
  have hZ' := (modAt_general M m 1 0 n (push Z s)).mp hZ
  obtain ⟨W,hW⟩ := proj_build M HV m d n X Z
  have h := projection_V0 M HV m d hm hd hdvd n (env5 X Z W X X)
  have eZ : Eval M n (env5 X Z W X X) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ'
  change _→Eval M n (env5 X Z W X X) (modAt d 0 2) at h
  have hR := h ⟨eZ,hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M d 1 0 n (push W s)).mpr
    ((modAt_general M d 0 2 n (env5 X Z W X X)).mp hR)

theorem rationalK_omit_divisor (p : Nat) [Fact p.Prime] (m : Nat) (hm : 0<m) (hdiv : p∣m) {a d b e c f : Nat}
    (ha : 0<a) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hba : b*d≤a*e) (hac : a*f<c*d) (hc : c<f) :
    ¬Provable (rationalK p a d b e) (guardedNativeGrant c f m) := by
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
  intro hh
  apply homit
  intro hg
  exact mod_project_at _ (actual_satisfies_V0 G) m p hm hp hdiv _ _
    ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp (hh hg))


theorem rationalK_omit_primePower (p : Nat) [Fact p.Prime] (k : Nat) {a d b e c f : Nat}
    (ha : 0<a) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (hba : b*d≤a*e) (hac : a*f<c*d) (hc : c<f) :
    ¬Provable (rationalK p a d b e) (guardedNativeGrant c f (p^(k+1))) :=
  rationalK_omit_divisor p _ (Nat.pow_pos (Fact.out : p.Prime).pos)
    (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) ha hd he hf hba hac hc

theorem realCut_primePower_spectrum (p : Nat) [Fact p.Prime] (k : Nat) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (realCut p s t) (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<s := by
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨u,hu₁,hu₂,hu⟩ := realCut_finiteProof p ht hst hs _ h
    exact rationalK_omit_primePower p k u.ha u.hd u.he hd u.hba
      ((rate_lt_iff u.hd hd).mp (hu₁.trans_le hbad)) had hu
  · intro h
    obtain ⟨u,hu₁,_,hu₃,hu₄⟩ := pointAbove hst hs (rate_pos ha hd).le (y:=0) le_rfl h ht
    have hx : Provable (rationalK p a d u.b u.e) (guardedNativeGrant a d (p^(k+1))) :=
      .axiomOf (Or.inl (Or.inr (Or.inr ⟨k,rfl⟩)))
    have hy := rationalK_mono p hd u.he ((rate_le_iff hd u.hd).mp hu₁.le)
      (Nat.le_refl _) _ hx
    exact derives_mono (fun z hz=>⟨u,hu₃,hu₄,hz⟩) hy

/-- Exact bare spectrum for EVERY separately fixed positive prime-power
    modulus, not only its first prime probe. -/
theorem bareRealCut_primePower_spectrum (p : Nat) [Fact p.Prime] (k : Nat) {s t : ℝ}
    (ht : 0<t) (hst : t≤s) (hs : s<1) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (bareRealCut p s t) (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<s := by
  constructor
  · intro h
    exact (realCut_primePower_spectrum p k ht hst hs ha hd had).mp
      (bareRealCut_into_enriched p ht hst hs _ h)
  · intro h
    exact .axiomOf (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩))

#print axioms mod_project_at
#print axioms rationalK_omit_divisor
#print axioms rationalK_omit_primePower
#print axioms realCut_primePower_spectrum
#print axioms bareRealCut_primePower_spectrum
end
end ATG.GuardedResourcePrograms
