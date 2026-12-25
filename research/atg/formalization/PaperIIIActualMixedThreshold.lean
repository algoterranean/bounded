import PaperIIIActualMixedBoolean

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATG.GuardedDualPrograms
noncomputable section

def BooleanProbeExpr.axisCandidates (e:BooleanProbeExpr) (i:Bool) : Finset ℝ := by
  classical
  exact insert 1 ((e.axisAtoms i).image Probe.rate)

theorem BooleanProbeExpr.axis_threshold (e:BooleanProbeExpr) (v:SideProbe→Prop) (i:Bool)
    {s:ℝ} (hs:s≤1) (H:AxisCutCompatible s (e.pos v i) (e.negSet v i)) :
    ∃ S∈e.axisCandidates i,s≤S ∧ S≤1 ∧ ∀ z∈e.axisAtoms i,v (i,z)↔z.rate<S := by
  classical
  let B := (e.negSet v i).image Probe.rate
  by_cases hB:B.Nonempty
  · let S:=B.min' hB
    have hS:S∈B:=Finset.min'_mem _ _
    obtain ⟨z,hz,hzr⟩:=Finset.mem_image.mp hS
    obtain ⟨hzm,hzv⟩:=(e.mem_negSet v i z).mp hz
    have hzA: z∈e.axisAtoms i:=(e.mem_axisAtoms i z).mpr hzm
    refine ⟨S,?_,?_,?_,?_⟩
    · unfold axisCandidates
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hzA,hzr⟩)
    · rw [←hzr]
      exact H.1 z hz
    · rw [←hzr]
      exact z.rate_proper.le
    · intro x hx
      have hxM: (i,x)∈e.support :=(e.mem_axisAtoms i x).mp hx
      constructor
      · intro hv
        rw [←hzr]
        exact H.2 x ((e.mem_pos v i x).mpr ⟨hxM,hv⟩) z hz
      · intro hxlt
        by_contra hn
        have hxB:x.rate∈B:=Finset.mem_image.mpr ⟨x,(e.mem_negSet v i x).mpr ⟨hxM,hn⟩,rfl⟩
        exact not_lt_of_ge (Finset.min'_le _ _ hxB) hxlt
  · refine ⟨1,by simp [axisCandidates],hs,le_rfl,?_⟩
    intro x hx
    have hv:v (i,x):=by
      by_contra hn
      have hxM: (i,x)∈e.support :=(e.mem_axisAtoms i x).mp hx
      exact hB ⟨x.rate,Finset.mem_image.mpr ⟨x,(e.mem_negSet v i x).mpr ⟨hxM,hn⟩,rfl⟩⟩
    exact iff_of_true hv x.rate_proper

theorem BooleanProbeExpr.eval_congr_support (e:BooleanProbeExpr) (v w:SideProbe→Prop)
    (h:∀ z∈e.support,v z↔w z) : e.eval v↔e.eval w := by
  induction e with
  | atom z=>exact h z (by simp [support])
  | truth=>rfl
  | falsum=>rfl
  | conj x y hx hy=>
    exact and_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))
  | disj x y hx hy=>
    exact or_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))
  | neg x hx=>exact not_congr (hx h)
  | imp x y hx hy=>
    exact imp_congr (hx (fun z hz=>h z (List.mem_append_left _ hz)))
      (hy (fun z hz=>h z (List.mem_append_right _ hz)))

theorem BooleanProbeExpr.threshold_compatible (e:BooleanProbeExpr) {s t S T:ℝ}
    (hs:s≤S) (ht:t≤T) : e.compatible s t (sideAdmitted S T) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro z hz
    have h := (e.mem_negSet (sideAdmitted S T) false z).mp hz
    exact hs.trans (le_of_not_gt h.2)
  · intro x hx y hy
    have h := (e.mem_pos (sideAdmitted S T) false x).mp hx
    have j := (e.mem_negSet (sideAdmitted S T) false y).mp hy
    exact (show x.rate<S from h.2).trans_le (le_of_not_gt j.2)
  · intro z hz
    have h := (e.mem_negSet (sideAdmitted S T) true z).mp hz
    exact ht.trans (le_of_not_gt h.2)
  · intro x hx y hy
    have h := (e.mem_pos (sideAdmitted S T) true x).mp hx
    have j := (e.mem_negSet (sideAdmitted S T) true y).mp hy
    exact (show x.rate<T from h.2).trans_le (le_of_not_gt j.2)

/-- The finite Boolean fragment is decided by the finite threshold grid
of used rational rates plus 1, restricted to points above the given
real source cuts. Thus no exponential space of arbitrary Boolean
valuations is needed for this selected fragment. -/
theorem mixedCut_boolean_finite_grid (p q:Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {s t b:ℝ} (hs:0<s) (ht:0<t) (hs1:s≤1) (ht1:t≤1) (hbs:b≤s) (hbt:b≤t)
    (e:BooleanProbeExpr) :
    Provable (mixedCut p q s t b) (e.formula p q) ↔
      ∀ S∈e.axisCandidates false,∀ T∈e.axisCandidates true,
        s≤S → S≤1 → t≤T → T≤1 → e.eval (sideAdmitted S T) := by
  rw [mixedCut_boolean_exact p q hpq hs ht hs1 ht1 hbs hbt]
  constructor
  · intro H S _ T _ hS _ hT _
    exact H _ (e.threshold_compatible hS hT)
  · intro H v hv
    obtain ⟨S,hSm,hsS,hS1,hSv⟩:=e.axis_threshold v false hs1 hv.1
    obtain ⟨T,hTm,htT,hT1,hTv⟩:=e.axis_threshold v true ht1 hv.2
    apply (e.eval_congr_support v (sideAdmitted S T) ?_).mpr (H S hSm T hTm hsS hS1 htT hT1)
    rintro ⟨i,z⟩ hz
    cases i
    · exact hSv z ((e.mem_axisAtoms false z).mpr hz)
    · exact hTv z ((e.mem_axisAtoms true z).mpr hz)

theorem BooleanProbeExpr.axisCandidates_card (e:BooleanProbeExpr) (i:Bool) :
    (e.axisCandidates i).card≤e.support.length+1 := by
  classical
  have hc:(e.axisAtoms i).card≤e.support.length := by
    unfold axisAtoms
    exact (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
  unfold axisCandidates
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_image_le).trans hc) 1)

theorem BooleanProbeExpr.grid_card_bound (e:BooleanProbeExpr) :
    ((e.axisCandidates false) ×ˢ (e.axisCandidates true)).card≤(e.support.length+1)^2 := by
  rw [Finset.card_product,pow_two]
  exact Nat.mul_le_mul (e.axisCandidates_card false) (e.axisCandidates_card true)

end
end ATGPaperIIIActualMixedCut
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.axis_threshold
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.eval_congr_support
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.threshold_compatible
#print axioms ATGPaperIIIActualMixedCut.mixedCut_boolean_finite_grid
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.axisCandidates_card
#print axioms ATGPaperIIIActualMixedCut.BooleanProbeExpr.grid_card_bound
