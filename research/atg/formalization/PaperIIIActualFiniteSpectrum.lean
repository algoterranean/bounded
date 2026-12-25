import PaperIIIActualFinitePrimeCut
import GuardedCrossSemanticOrder

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIIModNative PaperI.Native
noncomputable section

/-- Positive grants at a listed coordinate are exactly the actual native
    prime-power axioms. -/
theorem finitePrime_ax_mod (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (r k:Nat) (hr:r∈P) {a d:Nat} (ha:0<a) (had:a<d) (hcut:rate a d<s r) :
    Provable (finitePrimeCut P s b) (guardedNativeGrant a d (r^(k+1))) :=
  .axiomOf (Or.inr (Or.inl ⟨r,hr,a,d,k,ha,ha.trans had,had,hcut,rfl⟩))

/-- Full-rate bound including one. Pick an intermediate proper rational
    for cutoff equality at full scale, with no uniform proof length bound. -/
theorem finitePrime_mod_upper_full (P:Finset Nat) (s:Nat→ℝ) (b u:ℝ)
    (q r m:Nat) [Fact q.Prime] [Fact r.Prime] (hqr:q≠r)
    (hm:0<m) (hdiv:r∣m) (hP:∀ j∈P,Nat.Prime j) (hu:0<u) (hu1:u<1)
    (hb:b≤u) (hcap:∀ j∈P,j≠q→s j≤u)
    {a d:Nat} (ha:0<a) (had:a≤d) (huad:u≤rate a d) :
    ¬Provable (finitePrimeCut P s b) (guardedNativeGrant a d m) := by
  have hd:0<d:=ha.trans_le had
  rcases lt_or_eq_of_le had with hh|rfl
  · exact finitePrime_mod_upper P s b u q r m hqr hm hdiv hP hu hu1.le hb hcap ha hd hh huad
  · intro H
    obtain ⟨c,e,hc,he,hce,hlo,hhi⟩:=exists_rate_between hu.le hu1 le_rfl
    have hcross:c*a≤a*e := by nlinarith [Nat.mul_le_mul_left a hce.le]
    have hw:=provable_mod_weaken (finitePrimeCut P s b) (fun z hz=>Or.inl hz) m c e a a hm he hcross H
    exact finitePrime_mod_upper P s b u q r m hqr hm hdiv hP hu hu1.le hb hcap hc he hce hlo.le hw

/-- The exact strongest two axes: r is any coordinate that becomes a
    largest remaining coordinate after exempting q. This covers tied cuts
    as well, and all positive rational indices through one. -/
theorem finitePrime_top_axis (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (q r k:Nat) [Fact q.Prime] [Fact r.Prime] (hqr:q≠r) (hr:r∈P)
    (hP:∀ j∈P,Nat.Prime j) (hs:0<s r) (hs1:s r<1) (hb:b≤s r)
    (hcap:∀ j∈P,j≠q→s j≤s r) {a d:Nat} (ha:0<a) (had:a≤d) :
    Provable (finitePrimeCut P s b) (guardedNativeGrant a d (r^(k+1))) ↔ rate a d<s r := by
  constructor
  · intro H
    by_contra! hb'
    have hdvd:r∣r^(k+1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    exact finitePrime_mod_upper_full P s b (s r) q r _ hqr
      (Nat.pow_pos (Fact.out : r.Prime).pos) hdvd hP hs hs1 hb hcap ha had hb' H
  · intro hz
    have H:rate a d<1:=hz.trans hs1
    have ht:a<d := by
      by_contra! h
      have hEq:a=d:=le_antisymm had h
      subst d
      have he:rate a a=1:=by unfold rate; exact div_self (by exact_mod_cast (Nat.ne_of_gt ha))
      rw [he] at H
      exact (lt_irrefl _ H)
    exact finitePrime_ax_mod P s b r k hr ha ht hz

/-- Full actual B grant supplies every positive native modulus at the same
    scale, through the literal separately fixed native scanner. -/
theorem B_provable_mod (T:Theory) (HV:∀ z,V0.Axiom z→T z)
    (m a d:Nat) (hm:0<m) (ha:0<a) (H:Provable T (BGrant a d)) :
    Provable T (guardedNativeGrant a d m) := by
  apply (literal_complete _ _).mpr
  intro M HM
  have hv:Satisfies M V0.Axiom:=fun z hz=>HM z (HV z hz)
  have h:=B_native_fixed_grant M hv a d ha ((literal_complete _ _).mp H M HM)
    (markedCode m) (modCode m) (modCode_valid m hm)
  exact actual_fixed_to_guarded M hv m a d hm ha h

/-- General B resource lies strictly below the largest nonexempt cut.
    Choose the largest axis as anchor to obtain the second-highest bound.
    The code cannot prove a B rate merely because it is below this cap. -/
theorem finitePrime_B_upper (P:Finset Nat) (s:Nat→ℝ) (b u:ℝ)
    (q r:Nat) [Fact q.Prime] [Fact r.Prime] (hqr:q≠r)
    (hP:∀ j∈P,Nat.Prime j) (hu:0<u) (hu1:u<1)
    (hb:b≤u) (hcap:∀ j∈P,j≠q→s j≤u)
    {a d:Nat} (ha:0<a) (had:a≤d)
    (H:Provable (finitePrimeCut P s b) (BGrant a d)) : rate a d<u := by
  by_contra! hbad
  have hr:0<r:=(Fact.out : r.Prime).pos
  exact finitePrime_mod_upper_full P s b u q r r hqr hr (dvd_refl r) hP hu hu1 hb hcap ha had hbad
    (B_provable_mod _ (fun z hz=>Or.inl hz) r a d hr ha H)

theorem finitePrime_B_lower (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    {a d:Nat} (ha:0<a) (had:a<d) (hcut:rate a d<b) :
    Provable (finitePrimeCut P s b) (BGrant a d) :=
  .axiomOf (Or.inr (Or.inr ⟨a,d,ha,ha.trans had,had,hcut,rfl⟩))

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.finitePrime_ax_mod
#print axioms ATGPaperIIIActualMixedCut.finitePrime_mod_upper_full
#print axioms ATGPaperIIIActualMixedCut.finitePrime_top_axis
#print axioms ATGPaperIIIActualMixedCut.B_provable_mod
#print axioms ATGPaperIIIActualMixedCut.finitePrime_B_upper
#print axioms ATGPaperIIIActualMixedCut.finitePrime_B_lower
