import PaperIIIActualMixedSpectrum

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterSchedule
open ATGPaperIIINativeOnly PaperI.Native
noncomputable section

/-- The manuscript's exact finite-family sources, with positive prime
    powers at each coordinate and the original B formula at each baseline.
    All powers may subsequently be eliminated using the internal power rule. -/
def finitePrimeCut (P : Finset Nat) (s : Nat→ℝ) (b : ℝ) (z : FullFormula) : Prop :=
  V0.Axiom z ∨
  (∃ r∈P,∃ a d k : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<s r ∧ z=guardedNativeGrant a d (r^(k+1))) ∨
  (∃ a d : Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<b ∧ z=BGrant a d)

theorem upperAug_B (q a d : Nat) (ha:0<a) : Provable (upperAug q a d) (BGrant a d) := by
  apply (literal_complete _ _).mpr
  intro M HM
  have HF : Satisfies M (interpreterFixedFamily a d) := by
    intro z hz
    rcases hz with hv|⟨E,C,hcode,rfl⟩
    · exact HM _ (Or.inl (Or.inl hv))
    · exact HM _ (Or.inl (Or.inr (Or.inr (Or.inr ⟨E,C,hcode,rfl⟩))))
  exact (B_stage_models_iff_fixed_family M a d ha).mpr HF _ (Or.inr rfl)

/-- Exempt one full anchor p; all used nonanchor rates and B indices
    enter a single source below cap, with no assumption about mixed ACC. -/
theorem finitePrime_ax_into_upperAug (P : Finset Nat) (s : Nat→ℝ) (b u : ℝ)
    (q : Nat) (hP : ∀ r∈P,Nat.Prime r) (hu:0<u) (hu1:u≤1)
    (hb:b≤u) (hcap:∀ r∈P,r≠q→s r≤u)
    (z:FullFormula) (hz:finitePrimeCut P s b z) :
    ∃ a d:Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<u ∧ Provable (upperAug q a d) z := by
  rcases hz with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
  · obtain ⟨a,d,ha,hd,had,_,hrate⟩ := exists_rate_between (x:=0) le_rfl hu hu1
    exact ⟨a,d,ha,hd,had,hrate,.axiomOf (Or.inl (Or.inl hv))⟩
  · by_cases he:r=q
    · subst r
      obtain ⟨c,e,hc,he,hce,_,hcut⟩ := exists_rate_between (x:=0) le_rfl hu hu1
      exact ⟨c,e,hc,he,hce,hcut,.impI (.axiomOf (Or.inl (Or.inr (Or.inr (Or.inl ⟨k,rfl⟩)))))⟩
    · exact ⟨a,d,ha,hd,had,hrate.trans_le (hcap r hr he),
        .axiomOf (Or.inr ⟨_,Nat.pow_pos (hP r hr).pos,rfl⟩)⟩
  · exact ⟨a,d,ha,hd,had,hrate.trans_le hb,upperAug_B q a d ha⟩

theorem finitePrime_support_into_upperAug (P : Finset Nat) (s : Nat→ℝ) (b u : ℝ)
    (q : Nat) (hP : ∀ r∈P,Nat.Prime r) (hu:0<u) (hu1:u≤1)
    (hb:b≤u) (hcap:∀ r∈P,r≠q→s r≤u)
    (L : List FullFormula) (hL : ∀ z∈L,finitePrimeCut P s b z) :
    ∃ a d:Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<u ∧ ∀ z∈L,Provable (upperAug q a d) z := by
  induction L with
  | nil =>
    obtain ⟨a,d,ha,hd,had,_,hrate⟩ := exists_rate_between (x:=0) le_rfl hu hu1
    exact ⟨a,d,ha,hd,had,hrate,by simp⟩
  | cons z L ih =>
    obtain ⟨a,d,ha,hd,had,hr,hz⟩ := finitePrime_ax_into_upperAug P s b u q hP hu hu1 hb hcap z (hL z (by simp))
    obtain ⟨c,e,hc,he,hce,hr',hrest⟩ := ih (fun w hw=>hL w (by simp [hw]))
    by_cases h:rate a d≤rate c e
    · refine ⟨c,e,hc,he,hce,hr',?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact upperAug_mono q hd ((rate_le_iff hd he).mp h) _ hz
      · exact hrest _ hw
    · refine ⟨a,d,ha,hd,had,hr,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact hz
      · exact upperAug_mono q he ((rate_le_iff he hd).mp (le_of_not_ge h)) _ (hrest _ hw)

theorem finitePrime_proof_into_upperAug (P : Finset Nat) (s : Nat→ℝ) (b u : ℝ)
    (q : Nat) (hP : ∀ r∈P,Nat.Prime r) (hu:0<u) (hu1:u≤1)
    (hb:b≤u) (hcap:∀ r∈P,r≠q→s r≤u)
    (z:FullFormula) (hz:Provable (finitePrimeCut P s b) z) :
    ∃ a d:Nat,0<a ∧ 0<d ∧ a<d ∧ rate a d<u ∧ Provable (upperAug q a d) z := by
  obtain ⟨L,hL,hder⟩ := derives_finite_support hz
  obtain ⟨a,d,ha,hd,had,hr,hs⟩ := finitePrime_support_into_upperAug P s b u q hP hu hu1 hb hcap L hL
  exact ⟨a,d,ha,hd,had,hr,derives_replace hs hder⟩

/-- Exact upper omission for arbitrary fixed target modulus having a
    prime divisor distinct from the exempt full-characteristic anchor.
    The strict-cut equality boundary follows by finite proof support. -/
theorem finitePrime_mod_upper (P:Finset Nat) (s:Nat→ℝ) (b u:ℝ)
    (q r m:Nat) [Fact q.Prime] [Fact r.Prime] (hqr:q≠r)
    (hm:0<m) (hdiv:r∣m) (hP:∀ j∈P,Nat.Prime j) (hu:0<u) (hu1:u≤1)
    (hb:b≤u) (hcap:∀ j∈P,j≠q→s j≤u)
    {a d:Nat} (ha:0<a) (hd:0<d) (had:a<d) (huad:u≤rate a d) :
    ¬Provable (finitePrimeCut P s b) (guardedNativeGrant a d m) := by
  intro H
  obtain ⟨c,e,hc,he,hce,hr,hproof⟩ := finitePrime_proof_into_upperAug P s b u q hP hu hu1 hb hcap _ H
  exact upperAug_omit_opposite_divisor q r hqr m hm hdiv hc he hd
    ((rate_lt_iff he hd).mp (hr.trans_le huad)) had hproof

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.upperAug_B
#print axioms ATGPaperIIIActualMixedCut.finitePrime_ax_into_upperAug
#print axioms ATGPaperIIIActualMixedCut.finitePrime_support_into_upperAug
#print axioms ATGPaperIIIActualMixedCut.finitePrime_proof_into_upperAug
#print axioms ATGPaperIIIActualMixedCut.finitePrime_mod_upper
