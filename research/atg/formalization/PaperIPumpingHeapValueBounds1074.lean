import PaperIPumpingHeapFields1074

namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingHeapSelector1074 ATG.PaperIPumpingModelParse1073
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow
set_option maxHeartbeats 1500000
noncomputable section
variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include F HV ss

theorem suc_strict_mono (a b : M.Num) (h : strict M a b) : strict M (suc M a) (suc M b) :=
  ⟨suc_le_suc F _ _ h.1,fun e=>h.2 (F.B2 _ _ e)⟩

theorem suc_strict_reflect (a b : M.Num) (h : strict M (suc M a) (suc M b)) :
    strict M a b :=
  ⟨le_of_suc_le_suc F _ _ h.1,fun e=>h.2 (congrArg (suc M) e)⟩

theorem children_in_range (j n N r : M.Num) (C : Coord M ss j n (suc M r))
    (hN : suc M N=dbl M n) (hb : C.b≠M.one) :
    strict M (leftRow M r) N ∧ strict M (rightRow M r) N := by
  have hlt:strict M (suc M r) n:=by
    rcases F.B10 (suc M r) n with h|h
    · refine ⟨h,?_⟩
      intro e
      exact hb ((coord_leaf_iff F HV ss j n (suc M r) C).mpr (e ▸ le_refl F _))
    · exact False.elim (hb ((coord_leaf_iff F HV ss j n (suc M r) C).mpr h))
  have hl:=dbl_strict F HV ss _ _ hlt
  have hr:=odd_lt_dbl F HV ss _ _ hlt
  rw [←left_suc F HV ss,←hN] at hl
  rw [←right_suc F HV ss,←hN] at hr
  exact ⟨suc_strict_reflect F HV ss _ _ hl,suc_strict_reflect F HV ss _ _ hr⟩

theorem label_bound (j J n r : M.Num) (C : Coord M ss j n (suc M r))
    (hj : strict M j J) : strict M (label M C) (suc M J) := by
  classical
  unfold label
  by_cases h:r=M.zero
  · simp only [h,if_true]
    exact ⟨F.B9 _,Ne.symm (F.B1 _)⟩
  · simp only [h,if_false]
    have hH:=coord_height_le F HV ss _ _ _ C
    exact (F.B11 _ _).mp (le_trans F HV ss _ _ _
      (suc_le_of_strict F _ _ (le_strict_trans F HV ss _ _ _ hH hj)) (le_refl F _))

theorem value_bound (j J n N r p : M.Num) (C : Coord M ss j n (suc M r))
    (hj : strict M j J) (hN : suc M N=dbl M n) (hr : strict M r N)
    (hp : Par M r p) (k : Nat) (hk:k≤6) :
    M.le (value M C p k) (cap M (suc M J) n N) := by
  classical
  let q:=suc M J
  let Cb:=cap M q n N
  have hqC : M.le q Cb :=
    le_trans F HV ss _ _ _ (F.B8 _ _) (le_trans F HV ss _ _ _ (F.B8 _ _) (F.B8 _ _))
  have hnC : M.le n Cb := by
    have h : M.le n (M.add q n):=by rw [add_comm F HV ss];exact F.B8 _ _
    exact le_trans F HV ss _ _ _ h (le_trans F HV ss _ _ _ (F.B8 _ _) (F.B8 _ _))
  have hNC : M.le N Cb := by
    have h : M.le N (M.add (M.add q n) N):=by rw [add_comm F HV ss];exact F.B8 _ _
    exact le_trans F HV ss _ _ _ h (F.B8 _ _)
  have h1C : M.le M.one Cb:=by
    exact le_trans F HV ss _ _ _ (one_le_positive F HV ss q ⟨F.B9 _,Ne.symm (F.B1 _)⟩) hqC
  have hspan:=coord_span F HV ss j n (suc M r) C
  have hP : M.le p N:=by
    by_cases h:r=M.zero
    · have hp0 := parent_unique F HV ss r p M.zero hp (Or.inl ⟨h,rfl⟩)
      exact hp0.symm ▸ F.B9 _
    · exact le_trans F HV ss _ _ _ (parent_lt F HV ss r p h hp).1 hr.1
  have hs : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact le_trans F HV ss _ _ _ (label_bound F HV ss _ _ _ _ C hj).1 hqC
  · exact le_trans F HV ss _ _ _ hspan.1.1 (le_trans F HV ss _ _ _ hspan.2 hnC)
  · exact le_trans F HV ss _ _ _ hspan.2 hnC
  · exact le_trans F HV ss _ _ _ hP hNC
  · change M.le (lfield M C) Cb
    unfold lfield
    by_cases hb:C.b=M.one
    · simp [hb];exact F.B9 _
    · simp only [hb,if_false]
      exact le_trans F HV ss _ _ _ (children_in_range F HV ss _ _ _ _ C hN hb).1.1 hNC
  · change M.le (rfield M C) Cb
    unfold rfield
    by_cases hb:C.b=M.one
    · simp [hb];exact F.B9 _
    · simp only [hb,if_false]
      exact le_trans F HV ss _ _ _ (children_in_range F HV ss _ _ _ _ C hN hb).2.1 hNC
  · change M.le (branch M C) Cb
    unfold branch
    by_cases hb:C.b=M.one
    · simp [hb];exact F.B9 _
    · simpa [hb] using h1C

#print axioms children_in_range
#print axioms label_bound
#print axioms value_bound
end
end ATG.PaperIPumpingHeapCoords1074
