import PaperIIIProfileActualCounts
import PaperIIIActualKOperations

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.PaperIIICatalan ATGPaperIII ATGPaperIII.Intervals ATGPaperIIIInterpreterGrant
noncomputable section

def KGridPoint (u:Interval) : KPoint :=
  ⟨gridLeft u,gridRight u,gridRight_pos u,by
    unfold gridLeft gridRight
    linarith [gridRate_third u.l,gridRate_third u.r],gridLeft_lt u⟩

def actualKGridPoints (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    PointTheory Interval KAtom FullFormula where
  le := Below
  refl _ := ⟨le_rfl,le_rfl⟩
  trans := fun {u v w} => below_trans u v w
  T u := (actualKPointTheory p q hpq).T (KGridPoint u)
  monotone := fun {u v} h => (actualKPointTheory p q hpq).monotone ((interval_grid_order u v).mp h)
  atom u z := (KGridPoint u).admitted z
  clause L := disjunction (L.map (KAtom.formula p))
  clauseExact u L _ := actualK_clause_exact p q hpq (KGridPoint u) L
  separates u v h := KPoint.separates (KGridPoint u) (KGridPoint v)
    (fun hh=>h ((interval_grid_order u v).mpr hh))

theorem KGrid_join (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (u v:Interval) (z:FullFormula) :
    Provable (fun f=>(actualKGridPoints p q hpq).T u f ∨ (actualKGridPoints p q hpq).T v f) z ↔
      (actualKGridPoints p q hpq).T (join u v) z := by
  have h := actualK_deductive_join p (KGridPoint u) (KGridPoint v) z
  change _ ↔ Provable (actualKCut p (gridLeft (join u v)) (gridRight (join u v))) z
  rw [grid_left_join,grid_right_join]
  exact h

def actualKGridProfileSet (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j:Nat) : Set Theory :=
  Set.range (fun x:ProfileFiber n i j=>actualMeet (actualKGridPoints p q hpq) (toIntervals n x.val))

theorem KGridProfile_injective (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j:Nat) : Function.Injective
      (fun x:ProfileFiber n i j=>actualMeet (actualKGridPoints p q hpq) (toIntervals n x.val)) := by
  intro x y h
  apply Subtype.ext
  exact (intervalsEquiv n).injective (actualMeet_injective (actualKGridPoints p q hpq) (fun _ _=>Iff.rfl) n h)

noncomputable def KGridProfileFintype (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    (n i j:Nat) : Fintype (actualKGridProfileSet p q hpq n i j) :=
  Fintype.ofEquiv _ (Equiv.ofInjective _ (KGridProfile_injective p q hpq n i j))

theorem KGridProfile_card (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) (n i j:Nat) :
    @Fintype.card _ (KGridProfileFintype p q hpq n i j)=Fintype.card (ProfileFiber n i j) :=
  (@Fintype.card_congr (ProfileFiber n i j) (actualKGridProfileSet p q hpq n i j)
    inferInstance (KGridProfileFintype p q hpq n i j)
    (Equiv.ofInjective _ (KGridProfile_injective p q hpq n i j))).symm

theorem KGridProfile_H (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j:Nat} (x:ProfileFiber n i j) (k a d:Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    actualMeet (actualKGridPoints p q hpq) (toIntervals n x.val)
      (guardedNativeGrant a d (p^(k+1))) ↔ rate a d<1-gridRate j := by
  have hp:=profile_left_endpoint x
  constructor
  · intro h
    obtain ⟨u,hu,hu'⟩:=hp.1
    have hh:=(actualK_power_spectrum p k (KGridPoint u).tpos (KGridPoint u).tle
      (KGridPoint u).sproper ha hd had).mp (h u hu)
    simpa [KGridPoint,gridLeft,hu'] using hh
  · intro h u hu
    have hm:1-gridRate j≤gridLeft u:=by unfold gridLeft;linarith [gridRate_strict.monotone (hp.2 u hu)]
    exact (actualK_power_spectrum p k (KGridPoint u).tpos (KGridPoint u).tle
      (KGridPoint u).sproper ha hd had).mpr (h.trans_le hm)

theorem KGridProfile_B (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j:Nat} (x:ProfileFiber n i j) (a d:Nat) (ha:0<a) (hd:0<d) (had:a<d) :
    actualMeet (actualKGridPoints p q hpq) (toIntervals n x.val)
      (BGrant a d) ↔ rate a d<gridRate i := by
  have hp:=profile_right_endpoint x
  constructor
  · intro h
    obtain ⟨u,hu,hu'⟩:=hp.1
    have hh:=(actualK_B_spectrum p q hpq (KGridPoint u).tpos (KGridPoint u).tle
      (KGridPoint u).sproper ha hd had).mp (h u hu)
    simpa [KGridPoint,gridRight,hu'] using hh
  · intro h u hu
    exact (actualK_B_spectrum p q hpq (KGridPoint u).tpos (KGridPoint u).tle
      (KGridPoint u).sproper ha hd had).mpr (h.trans_le (gridRate_strict.monotone (hp.2 u hu)))

theorem KGridProfile_separated (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j:Nat} (hi:i<n) (hj:j<n) (h:j ≤ i) :
    @Fintype.card _ (KGridProfileFintype p q hpq n i j)=(n-i-1+j).choose j :=
  (KGridProfile_card p q hpq n i j).trans (profile_separated_card hi hj h)

theorem KGridProfile_extreme (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n:Nat} (hn:0<n) :
    @Fintype.card _ (KGridProfileFintype p q hpq n 0 (n-1))=catalan (n-1) :=
  (KGridProfile_card p q hpq n 0 (n-1)).trans (profile_extreme_all hn)

theorem KGridProfile_DP (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {n i j:Nat} (hi:i<n) (hj:j<n) :
    @Fintype.card _ (KGridProfileFintype p q hpq n i j)=fiberDP i j 0 n 0 :=
  (KGridProfile_card p q hpq n i j).trans (profile_DP_exact hi hj)

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.KGrid_join
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_injective
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_card
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_H
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_B
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_separated
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_extreme
#print axioms ATGPaperIIIActualMixedCut.KGridProfile_DP
