import PaperIIIActualFiniteSpectrum

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIICNBareNative
noncomputable section

/-- Actual provable spectrum, including zero and every positive rational
    grant index <=1 that is provable in the literal calculus. -/
def provedRates (T : Theory) (G : Nat→Nat→FullFormula) : Set ℝ :=
  {x | x=0 ∨ ∃ a d:Nat,0<a ∧ a≤d ∧ x=rate a d ∧ Provable T (G a d)}

def actualCut (T : Theory) (G : Nat→Nat→FullFormula) : ℝ := sSup (provedRates T G)

theorem provedRates_nonempty (T : Theory) (G : Nat→Nat→FullFormula) :
    (provedRates T G).Nonempty := ⟨0,Or.inl rfl⟩

theorem provedRates_bdd (T : Theory) (G : Nat→Nat→FullFormula) :
    BddAbove (provedRates T G) := by
  refine ⟨1,?_⟩
  intro x hx
  rcases hx with rfl|⟨a,d,ha,had,rfl,hp⟩
  · norm_num
  · rcases lt_or_eq_of_le had with hh|rfl
    · exact (rate_proper (ha.trans_le had) hh).le
    · unfold rate
      rw [div_self (by exact_mod_cast (Nat.ne_of_gt ha))]

theorem actualCut_bounds (T : Theory) (G : Nat→Nat→FullFormula) :
    0≤actualCut T G ∧ actualCut T G≤1 := by
  exact ⟨le_csSup (provedRates_bdd T G) (Or.inl rfl),
    csSup_le (provedRates_nonempty T G) (fun z hz=>(show (1:ℝ)∈upperBounds (provedRates T G) from by
      intro y hy
      rcases hy with rfl|⟨a,d,ha,had,rfl,hp⟩
      · norm_num
      · rcases lt_or_eq_of_le had with hh|rfl
        · exact (rate_proper (ha.trans_le had) hh).le
        · unfold rate; rw [div_self (by exact_mod_cast (Nat.ne_of_gt ha))]) hz)⟩

theorem actualCut_mono {T U : Theory} {G:Nat→Nat→FullFormula}
    (H:∀ z,Provable T z→Provable U z) : actualCut T G≤actualCut U G := by
  apply csSup_le (provedRates_nonempty T G)
  intro x hx
  apply le_csSup (provedRates_bdd U G)
  rcases hx with rfl|⟨a,d,ha,had,rfl,hp⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a,d,ha,had,rfl,H _ hp⟩

/-- Strictly below the actual supremum, a positive rational is provable
    whenever grant theoremhood is monotone. No assumption that the
    supremum itself is rational or provable. -/
theorem actualCut_below (T : Theory) (G : Nat→Nat→FullFormula)
    (weaken : ∀ a d c e:Nat,0<d→a*e≤c*d→Provable T (G c e)→Provable T (G a d))
    {a d:Nat} (ha:0<a) (hd:0<d) (hcut:rate a d<actualCut T G) :
    Provable T (G a d) := by
  obtain ⟨x,hx,hx'⟩:=exists_lt_of_lt_csSup (provedRates_nonempty T G) hcut
  rcases hx with rfl|⟨c,e,hc,hce,rfl,hp⟩
  · exact False.elim (not_lt_of_ge (rate_pos ha hd).le hx')
  · exact weaken a d c e hd ((rate_le_iff hd (hc.trans_le hce)).mp hx'.le) hp

theorem actualCut_ge (T : Theory) (G : Nat→Nat→FullFormula) (s:ℝ) (hs:0≤s) (hs1:s≤1)
    (base:∀ a d:Nat,0<a → a<d → rate a d<s → Provable T (G a d)) :
    s≤actualCut T G := by
  by_contra! hbad
  obtain ⟨a,d,ha,hd,had,hlo,hhi⟩:=exists_rate_between (actualCut_bounds T G).1 hbad hs1
  have hp:=base a d ha had hhi
  have H:rate a d≤actualCut T G:=le_csSup (provedRates_bdd T G)
    (Or.inr ⟨a,d,ha,had.le,rfl,hp⟩)
  exact (not_lt_of_ge H hlo)

theorem provable_mod_power (T:Theory) (HV:∀ z,V0.Axiom z→T z)
    (m k a d:Nat) (hm:0<m) :
    Provable T (guardedNativeGrant a d (m^(k+1))) ↔ Provable T (guardedNativeGrant a d m) := by
  constructor
  · intro H
    apply (literal_complete _ _).mpr
    intro M HM
    exact (pureNative_power M (fun z hz=>HM z (HV z hz)) m k a d hm).mp
      ((literal_complete _ _).mp H M HM)
  · intro H
    apply (literal_complete _ _).mpr
    intro M HM
    exact (pureNative_power M (fun z hz=>HM z (HV z hz)) m k a d hm).mpr
      ((literal_complete _ _).mp H M HM)

def profileMod (T:Theory) (r:Nat) : ℝ := actualCut T (fun a d=>guardedNativeGrant a d r)
def profileB (T:Theory) : ℝ := actualCut T BGrant

theorem profile_extensive_mod (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (r:Nat) (hr:r∈P) (hs:0≤s r) (hs1:s r≤1) :
    s r≤profileMod (finitePrimeCut P s b) r := by
  apply actualCut_ge _ _ _ hs hs1
  intro a d ha had hcut
  have H:=finitePrime_ax_mod P s b r 0 hr ha had hcut
  simpa using H

theorem profile_extensive_B (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (hb:0≤b) (hb1:b≤1) : b≤profileB (finitePrimeCut P s b) := by
  apply actualCut_ge _ _ _ hb hb1
  exact fun a d ha had hcut=>finitePrime_B_lower P s b ha had hcut

/-- Exact theory equality after closing each resource by its actual
    provability supremum. It includes ordinary arbitrary formulas, not
    only grant atoms. Infinitary axioms are external sets; proofs are
    still finite. -/
theorem finitePrime_profile_eq (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (hP:∀ r∈P,Nat.Prime r) (hs:∀ r∈P,0≤s r ∧ s r≤1) (hb:0≤b) (hb1:b≤1)
    (z:FullFormula) :
    Provable (finitePrimeCut P s b) z ↔
    Provable (finitePrimeCut P (profileMod (finitePrimeCut P s b)) (profileB (finitePrimeCut P s b))) z := by
  let T:=finitePrimeCut P s b
  constructor
  · intro H
    apply derives_mono _ H
    intro w hw
    rcases hw with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl ⟨r,hr,a,d,k,ha,hd,had,
        hrate.trans_le (profile_extensive_mod P s b r hr (hs r hr).1 (hs r hr).2),rfl⟩)
    · exact Or.inr (Or.inr ⟨a,d,ha,hd,had,hrate.trans_le (profile_extensive_B P s b hb hb1),rfl⟩)
  · intro H
    apply derives_replace _ H
    intro w hw
    rcases hw with hv|⟨r,hr,a,d,k,ha,hd,had,hrate,rfl⟩|⟨a,d,ha,hd,had,hrate,rfl⟩
    · exact .axiomOf (Or.inl hv)
    · have hpos:0<r:=(hP r hr).pos
      apply (provable_mod_power T (fun z hz=>Or.inl hz) r k a d hpos).mpr
      apply actualCut_below T (fun a d=>guardedNativeGrant a d r) _ ha hd hrate
      exact fun u v c e hv hh HP=>provable_mod_weaken T (fun z hz=>Or.inl hz) r u v c e hpos hv hh HP
    · apply actualCut_below T BGrant _ ha hd hrate
      exact fun u v c e hv hh HP=>provable_B_weaken T (fun z hz=>Or.inl hz) u v c e hv hh HP

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.provedRates_nonempty
#print axioms ATGPaperIIIActualMixedCut.provedRates_bdd
#print axioms ATGPaperIIIActualMixedCut.actualCut_bounds
#print axioms ATGPaperIIIActualMixedCut.actualCut_mono
#print axioms ATGPaperIIIActualMixedCut.actualCut_below
#print axioms ATGPaperIIIActualMixedCut.actualCut_ge
#print axioms ATGPaperIIIActualMixedCut.provable_mod_power
#print axioms ATGPaperIIIActualMixedCut.profile_extensive_mod
#print axioms ATGPaperIIIActualMixedCut.profile_extensive_B
#print axioms ATGPaperIIIActualMixedCut.finitePrime_profile_eq
