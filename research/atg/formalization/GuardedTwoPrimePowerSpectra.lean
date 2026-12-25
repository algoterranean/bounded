import GuardedTwoPrimeCuts
import GuardedDivisorSpectra

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.NonstandardArithmetic ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIITrace ATG.GuardedRationalScales
open ATGPaperIIIModSyntax ATGPaperIIIModNative Filter PaperI.NativeFormula PaperI.Native
noncomputable section

/-- The actual mixed-prime proof uses one containing characteristic at a time.
Supply the same named hull simultaneously satisfying all upperAug source
axioms, and retaining the concrete omitted opposite-modulus input. -/
theorem augmented_omission_seed (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ∃ G : GuardedSeed,
      Satisfies (hull G) (upperAug p a d) ∧
      0<3*d*e ∧
      (∀ i,G.host i=2^((i+1)^(3*d*e))) ∧
      (∀ᶠ i in (U : Filter Nat),Guard b e (2^((i+1)^(a*e+2*b*d))+q) (2^((i+1)^(3*d*e)))) ∧
      (∀ t : GProgram, Allowed G t → ∀ᶠ i in (U : Filter Nat),
        ¬ModLocal q (2^((i+1)^(a*e+2*b*d))+q) (trim (G.input i)) (sr G t i)) := by
  have hp := (Fact.out : p.Prime).pos
  let A₀:=3*a*e
  let A:=2*a*e+b*d
  let B:=a*e+2*b*d
  let L:=3*d*e
  obtain ⟨hA₀,hA₀A,hAB,hBL,hscale,hBR⟩:=triple_ratio_scales ha hd he hab hb
  have hL : 0<L := by omega
  have had : a≤d := by
    have hm := Nat.mul_lt_mul_of_pos_right hb hd
    by_contra! hh
    have h := Nat.mul_le_mul_right e (Nat.le_of_lt hh)
    nlinarith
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
  exact ⟨G,hsource,hL,fun _=>rfl,hguard,fun t _=>hfail t⟩

theorem upperAug_omit_opposite_divisor (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (m : Nat) (hm : 0<m) (hdiv : q∣m)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (upperAug p a d) (guardedNativeGrant b e m) := by
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed p q hpq ha hd he hab hb
  have hq := (Fact.out : q.Prime).pos
  have homit := actual_omit_guardedModGrant G b e (a*e+2*b*d) (3*d*e) q hq hL hhost hguard hfail
  apply countermodel_nonproof _ hsource (targetEnv G (a*e+2*b*d) (3*d*e) q) (fun _=>inputStr G)
  intro h
  apply homit
  intro hg
  exact mod_project_at _ (actual_satisfies_V0 G) m q hm hq hdiv _ _
    ((nativeOnly_iff _ (actual_satisfies_V0 G) m hm _ _).mp (h hg))

theorem upperAug_omit_fixedScanner (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {a d b e : Nat} (ha : 0<a) (hd : 0<d) (he : 0<e)
    (hab : a*e<b*d) (hb : b<e) :
    ¬Provable (upperAug p a d) (fixedPrefixGrant b e (markedCode q) (modCode q)) := by
  obtain ⟨G,hsource,hL,hhost,hguard,hfail⟩ :=
    augmented_omission_seed p q hpq ha hd he hab hb
  have hbpos : 0<b := by
    by_contra! hh
    have hb0 : b=0 := by omega
    rw [hb0,zero_mul] at hab
    omega
  obtain ⟨K,hK,hscale⟩ := exists_padding_constant (i:=b) (j:=e) (D:=4) hbpos
  apply countermodel_nonproof _ hsource
    (fixedEnv G (a*e+2*b*d) (3*d*e) q K) (fixedSEnv G (a*e+2*b*d) (3*d*e) q)
  exact actual_omit_fixedScanner G b e (a*e+2*b*d) (3*d*e) q K
    (Fact.out : q.Prime).pos hL hK hscale hhost hguard hfail

theorem twoPrime_first_power_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (k : Nat) {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (twoPrimeCut p q s t b) (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<s := by
  constructor
  · intro hz
    by_contra! hbad
    obtain ⟨c,e,hc,he,hce,hr,hproof⟩ :=
      twoPrime_proof_into_upperAug p q hs hs1 hb _ hz
    exact upperAug_omit_opposite_divisor q p (Ne.symm hpq) _
      (Nat.pow_pos (Fact.out : p.Prime).pos)
      (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hc he hd
      ((rate_lt_iff he hd).mp (hr.trans_le hbad)) had hproof
  · intro h
    exact .axiomOf (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩))

theorem twoPrime_second_power_spectrum (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) (k : Nat) {s t b : ℝ} (ht : 0<t) (ht1 : t≤1) (hb : b≤t)
    {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    Provable (twoPrimeCut p q s t b) (guardedNativeGrant a d (q^(k+1))) ↔ rate a d<t := by
  have H := twoPrime_first_power_spectrum q p (Ne.symm hpq) k (s:=t) (t:=s) ht ht1 hb ha hd had
  constructor
  · intro h
    exact H.mp (derives_mono (fun z hz=>(twoPrimeCut_swap p q s t b z).mp hz) h)
  · intro h
    exact derives_mono (fun z hz=>(twoPrimeCut_swap p q s t b z).mpr hz) (H.mpr h)

/-- Paper III's upper bound on possible mixed-prime general synergy,
expressed for the actual all-fixed-code schema (not one uniform B axiom).
At and above either modular cutoff the entire schema cannot be proved;
below the baseline it is given. The intervening interval is not classified. -/
theorem twoPrime_fixed_schema_bounds (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (hs : 0<s) (ht : 0<t) (hs1 : s≤1) (ht1 : t≤1)
    (hb : b≤s) (hbt : b≤t) {a d : Nat} (ha : 0<a) (hd : 0<d) (had : a<d) :
    ((rate a d<b) → ∀ E C,parseMarked .search E=some C →
      Provable (twoPrimeCut p q s t b) (fixedPrefixGrant a d E C)) ∧
    ((∀ E C,parseMarked .search E=some C →
      Provable (twoPrimeCut p q s t b) (fixedPrefixGrant a d E C)) → rate a d<min s t) := by
  constructor
  · intro h E C hC
    exact .axiomOf (Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h,hC,rfl⟩)))
  · intro H
    apply lt_min
    · by_contra! hbad
      have hz := H (markedCode p) (modCode p) (modCode_valid p (Fact.out : p.Prime).pos)
      obtain ⟨c,e,hc,he,hce,hr,hproof⟩ :=
        twoPrime_proof_into_upperAug p q hs hs1 hb _ hz
      exact upperAug_omit_fixedScanner q p (Ne.symm hpq) hc he hd
        ((rate_lt_iff he hd).mp (hr.trans_le hbad)) had hproof
    · by_contra! hbad
      have hz := H (markedCode q) (modCode q) (modCode_valid q (Fact.out : q.Prime).pos)
      have hz' := derives_mono (fun z hz=>(twoPrimeCut_swap p q s t b z).mp hz) hz
      obtain ⟨c,e,hc,he,hce,hr,hproof⟩ :=
        twoPrime_proof_into_upperAug q p ht ht1 hbt _ hz'
      exact upperAug_omit_fixedScanner p q hpq hc he hd
        ((rate_lt_iff he hd).mp (hr.trans_le hbad)) had hproof

#print axioms augmented_omission_seed
#print axioms upperAug_omit_opposite_divisor
#print axioms upperAug_omit_fixedScanner
#print axioms twoPrime_first_power_spectrum
#print axioms twoPrime_second_power_spectrum
#print axioms twoPrime_fixed_schema_bounds
end
end ATG.GuardedResourcePrograms
