import PaperIIIActualKFullPatterns
import PaperIIIActualMixedLogic
import PaperIII

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms ATG.PaperIIICatalan ATGPaperIII
noncomputable section

structure KPoint where
  s:ℝ
  t:ℝ
  tpos:0<t
  tle:t≤s
  sproper:s<1

def KPoint.le (u v:KPoint) := u.s≤v.s ∧ u.t≤v.t

abbrev KAtom := Bool×WideProbe

def KAtom.formula (p:Nat) (z:KAtom) : FullFormula :=
  if z.1 then z.2.Bsentence else z.2.Hsentence p

def KPoint.admitted (u:KPoint) (z:KAtom) : Prop :=
  z.2.rate < if z.1 then u.t else u.s

theorem KPoint.admitted_provable (p:Nat) (u:KPoint) (z:KAtom)
    (H:u.admitted z) : Provable (actualKCut p u.s u.t) (KAtom.formula p z) := by
  rcases z with ⟨b,w⟩
  have hr:w.rate<1:=by
    cases b
    · exact (show w.rate<u.s from H).trans u.sproper
    · exact (show w.rate<u.t from H).trans (u.tle.trans_lt u.sproper)
  have hp:w.a<w.d:=by
    rcases lt_or_eq_of_le w.le with h|h
    · exact h
    · exact False.elim (not_lt_of_ge (w.rate_eq_one h).ge hr)
  apply (literal_complete _ _).mpr
  intro M HM
  cases b
  · apply close_from_all M
    exact HM _ (Or.inr (Or.inl ⟨w.a,w.d,w.k,w.pos,w.den_pos,hp,H,rfl⟩))
  · apply close_from_all M
    exact HM _ (Or.inr (Or.inr ⟨w.a,w.d,w.pos,w.den_pos,hp,H,rfl⟩))

def KListAxis (L:List KAtom) (b:Bool) : Finset WideProbe := by
  classical
  exact (L.filterMap (fun z=>if z.1=b then some z.2 else none)).toFinset

theorem mem_KListAxis (L:List KAtom) (b:Bool) (z:WideProbe) :
    z∈KListAxis L b ↔ (b,z)∈L := by
  classical
  unfold KListAxis
  rw [List.mem_toFinset,List.mem_filterMap]
  constructor
  · rintro ⟨⟨c,x⟩,hx,he⟩
    by_cases hc:c=b
    · subst c
      simp at he
      subst x
      exact hx
    · simp [hc] at he
  · intro h
    exact ⟨(b,z),h,by simp⟩

/-- Exact finite clause spectrum in the literal actual K theory. It
    includes both prime-power and interpreter probes at the full
    endpoint. The all-false case uses one actual common countermodel. -/
theorem actualK_clause_exact (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u:KPoint) (L:List KAtom) :
    Provable (actualKCut p u.s u.t) (disjunction (L.map (KAtom.formula p))) ↔
      ∃ z∈L,u.admitted z := by
  classical
  constructor
  · intro H
    by_contra! hbad
    let B₁:=KListAxis L false
    let B₂:=KListAxis L true
    have hc:KWideCompatible u.s u.t ∅ B₁ ∅ B₂ := by
      refine ⟨⟨?_,by simp⟩,⟨?_,by simp⟩,by simp⟩
      · intro y hy
        have hh:=hbad (false,y) ((mem_KListAxis L false y).mp hy)
        exact le_of_not_gt hh
      · intro y hy
        have hh:=hbad (true,y) ((mem_KListAxis L true y).mp hy)
        exact le_of_not_gt hh
    obtain ⟨M,HM,n,ss,hΓ⟩:=actualK_wide_finite_pattern p q hpq u.tpos u.tle u.sproper
      ∅ B₁ ∅ B₂ hc
    obtain ⟨_,hB₁,_,hB₂⟩:=(wideKContext_iff M p ∅ B₁ ∅ B₂ n ss).mp hΓ
    obtain ⟨z,hz,hz'⟩:=(disjunction_holds M n ss _).mp (theorem_sound H M HM n ss)
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    rcases a with ⟨b,w⟩
    cases b
    · exact hB₁ w ((mem_KListAxis L false w).mpr ha) hz'
    · exact hB₂ w ((mem_KListAxis L true w).mpr ha) hz'
  · rintro ⟨z,hz,h⟩
    exact disjunction_insert _ (List.mem_map_of_mem hz) (KPoint.admitted_provable p u z h)

/-- Exact separation by a selected literal rational probe, with no
    assumptions about arbitrary old-language formulas. -/
theorem KPoint.separates (u v:KPoint) (H:¬u.le v) :
    ∃ z:KAtom,u.admitted z ∧ ¬v.admitted z := by
  by_cases h:u.s≤v.s
  · have h' : v.t<u.t:=lt_of_not_ge (fun ht=>H ⟨h,ht⟩)
    obtain ⟨a,d,ha,hd,had,hl,hh⟩:=exists_rate_between v.tpos.le h' (u.tle.trans u.sproper.le)
    let z:WideProbe:=⟨0,a,d,ha,had.le⟩
    exact ⟨(true,z),hh,not_lt_of_ge hl.le⟩
  · have h':v.s<u.s:=lt_of_not_ge h
    obtain ⟨a,d,ha,hd,had,hl,hh⟩:=exists_rate_between
      (v.tpos.le.trans v.tle) h' u.sproper.le
    let z:WideProbe:=⟨0,a,d,ha,had.le⟩
    exact ⟨(false,z),hh,not_lt_of_ge hl.le⟩

/-- Actual finite meet lattice realization, using the verified common
    model and actual full literal proof calculus, not an abstract
    omission assumption. -/
def actualKPointTheory (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    PointTheory KPoint KAtom FullFormula where
  le := KPoint.le
  refl u := ⟨le_rfl,le_rfl⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩
  T u := fun z=>Provable (actualKCut p u.s u.t) z
  monotone := by
    intro u v h z hz
    exact derives_mono (K_ax_mono p h.1 h.2) hz
  atom := KPoint.admitted
  clause L := disjunction (L.map (KAtom.formula p))
  clauseExact u L _ := actualK_clause_exact p q hpq u L
  separates := KPoint.separates

theorem actualK_finite_common_order (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (A C:List KPoint) (hne:A≠[]) :
    (∀ z,(∀ u∈A,Provable (actualKCut p u.s u.t) z) →
      ∀ v∈C,Provable (actualKCut p v.s v.t) z) ↔
    ∀ v∈C,∃ u∈A,u.le v := by
  let R:=actualKPointTheory p q hpq
  exact (finite_common_order R A C hne).trans (dominance_iff_upward R (listSet A) (listSet C)).symm

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KPoint.admitted_provable
#print axioms ATGPaperIIIActualMixedCut.mem_KListAxis
#print axioms ATGPaperIIIActualMixedCut.actualK_clause_exact
#print axioms ATGPaperIIIActualMixedCut.KPoint.separates
#print axioms ATGPaperIIIActualMixedCut.actualK_finite_common_order
