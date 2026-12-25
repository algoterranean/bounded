import PaperIIICNBareMask

namespace ATGPaperIIICNBarePPow
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareMask

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem pow2_two : Pow2M M (nv M 2) := by
  have h := (pow2_double_iff F HV s M.one).mp (pow2_one F HV s)
  rwa [mul_one F HV s] at h

theorem selected_two_le (m u : M.Num) (Hm : MaskM M m) (Hu : Pow2M M u)
    (hb : LenBitM M u m) : M.le (nv M 2) u := by
  have hu1 : strict M M.one u := by
    refine ⟨one_le_positive F HV s u Hu.1,?_⟩
    intro h; rw [← h] at hb; exact Hm.1 hb
  have h := suc_le_of_strict F _ _ hu1
  rwa [← nv_two F HV s] at h

theorem root_rhs_iff (t m : M.Num) (ht : strict M (nv M 2) t) :
    (Pow4M M t ∧ ∃ a,M.le a t ∧ SqrtM M t a ∧ LenBitM M a m) ↔
      ∃ a,Pow2M M a ∧ t=M.mul a a ∧ LenBitM M a m := by
  constructor
  · rintro ⟨h4,a,ha,hs,hb⟩
    obtain ⟨b,hb',hp,hs',he⟩ := pow4_sqrt F HV s t h4
    have hh := sqrt_unique F HV s t a b hs hs'
    subst b
    exact ⟨a,hp,he,hb⟩
  · rintro ⟨a,ha,he,hb⟩
    exact ⟨he.symm ▸ pow2_sq_pow4 F HV s a ha,a,(root_proper F HV s t a ht ha he).1,
      he.symm ▸ sqrt_square F HV s a,hb⟩

theorem mask_truncate (m u : M.Num) (Hm : MaskM M m) (Hu : Pow2M M u)
    (hb : LenBitM M u m) : PPow2M M u := by
  have hmul := mul_pos F HV s _ _ (two_positive F) Hu.1
  obtain ⟨q,hq,r,hr,he,hrs⟩ := divmod_total F HV s m (M.mul (nv M 2) u) hmul
  have he' : m=M.add r (M.mul (M.mul (nv M 2) u) q) := by rw [add_comm F HV s,← he]
  have hbit (t : M.Num) (Ht : Pow2M M t) (ht : M.le t u) : LenBitM M t m ↔ LenBitM M t r := by
    rw [he']
    exact lenBit_add_doubled_power F HV s t u r q Ht Hu ht
  have hubit := (hbit u Hu (le_refl F _)).mp hb
  have hu2 := selected_two_le F HV s m u Hm Hu hb
  have hu1 : M.le M.one u := le_trans F HV s _ _ _ (by rw [← nv_one F HV s]; exact nv_le F 1 2 (by decide)) hu2
  refine ⟨Hu,r,?_,?_,?_,hubit⟩
  · rwa [← two_mul F HV s]
  · rwa [← two_mul F HV s]
  · refine ⟨fun h=>Hm.1 ((hbit M.one (pow2_one F HV s) hu1).mpr h),
      (hbit (nv M 2) (pow2_two F HV s) hu2).mp Hm.2.1,?_⟩
    intro t ht ⟨Hpt,ht2⟩
    have htu : M.le t u := by
      rcases F.B10 t u with h|h
      · exact h
      · by_cases heq:t=u
        · subst t; exact le_refl F _
        · have hgap := pow2_gap F HV s u t Hu Hpt ⟨h,Ne.symm heq⟩
          exact False.elim (hrs.2 (F.B7 _ _ hrs.1 (le_trans F HV s _ _ _ hgap ht)))
    have hrm : M.le r m := he' ▸ F.B8 _ _
    have htm := le_trans F HV s _ _ _ ht hrm
    rw [root_rhs_iff F HV s t r ht2,← hbit t Hpt htu,
      mask_at_pow4 F HV s m t Hm htm Hpt ht2]
    constructor
    · rintro ⟨a,ha,he,hba⟩
      have hroot := root_proper F HV s t a ht2 ha he
      exact ⟨a,ha,he,(hbit a ha (le_trans F HV s _ _ _ hroot.1 htu)).mp hba⟩
    · rintro ⟨a,ha,he,hba⟩
      have hroot := root_proper F HV s t a ht2 ha he
      exact ⟨a,ha,he,(hbit a ha (le_trans F HV s _ _ _ hroot.1 htu)).mpr hba⟩

theorem pow2_factor (x y : M.Num) (H : Pow2M M (M.mul x y)) : Pow2M M x := by
  have hx : strict M M.zero x := by
    refine ⟨F.B9 _,?_⟩
    intro he
    rw [← he,zero_mul F HV s] at H
    exact H.1.2 rfl
  have hy : strict M M.zero y := by
    refine ⟨F.B9 _,?_⟩
    intro he
    rw [← he,F.B5] at H
    exact H.1.2 rfl
  refine ⟨hx,?_⟩
  intro q hq ⟨hq1,hD⟩
  have hqp := le_strict_trans F HV s _ _ _ (F.B9 _) hq1
  have hxy : DvdM M x (M.mul x y) := (dvd_iff F HV s _ _ hx).mpr ⟨y,rfl⟩
  have hxle : M.le x (M.mul x y) := by rw [mul_comm F HV s]; exact mul_le_of_pos_left F HV s _ _ hy
  exact H.2 q (le_trans F HV s _ _ _ hq hxle) ⟨hq1,dvd_trans F HV s _ _ _ hqp hD hxy⟩

theorem ppow2_square_down (u : M.Num) (H : PPow2M M (M.mul u u)) : PPow2M M u := by
  obtain ⟨Hsq,m,hm,hm',Hm,hb⟩ := H
  have hu := pow2_factor F HV s u u Hsq
  have hsu := selected_two_le F HV s m (M.mul u u) Hm Hsq hb
  have hu1 : strict M M.one u := by
    refine ⟨one_le_positive F HV s u hu.1,?_⟩
    intro he
    rw [← he,one_mul F HV s] at hsu
    rw [← nv_one F HV s] at hsu
    exact (nv_strict F 1 2 (by decide)).2 (F.B7 _ _ (nv_le F 1 2 (by decide)) hsu)
  have hu2 := suc_le_of_strict F _ _ hu1
  rw [← nv_two F HV s] at hu2
  have hsq : M.le (nv M 4) (M.mul u u) := by
    have hh := square_mono F HV s _ _ hu2
    rwa [nv_mul F] at hh
  have h2' := strict_le_trans F HV s _ _ _ (nv_strict F 2 4 (by decide)) hsq
  obtain ⟨a,ha,he,hba⟩ := (mask_at_pow4 F HV s m (M.mul u u) Hm
    (lenBit_lt_double F HV s _ _ hb) Hsq h2').mp hb
  have hau := sqrt_unique F HV s _ a u (he.symm ▸ sqrt_square F HV s a) (sqrt_square F HV s u)
  -- the first transport direction is determined by its explicit square equation
  subst a
  exact mask_truncate F HV s m u Hm hu hba

theorem ppow2_square_up (u : M.Num) (H : PPow2M M u) : PPow2M M (M.mul u u) := by
  obtain ⟨Hu,m,hm,hm',Hm,hb⟩ := H
  let v := M.mul u u
  let n := M.add m v
  have Hv := pow2_mul F HV s u u Hu Hu
  have hu2 := selected_two_le F HV s m u Hm Hu hb
  have hu1 : M.le M.one u := le_trans F HV s _ _ _ (by rw [← nv_one F HV s]; exact nv_le F 1 2 (by decide)) hu2
  have hm'v : strict M m v := by
    rw [← two_mul F HV s] at hm'
    exact strict_le_trans F HV s _ _ _ hm' (mul_mono F HV s _ _ u hu2)
  have hn : strict M n (M.add v v) := by
    change strict M (M.add m v) (M.add v v)
    rw [add_comm F HV s m v]
    exact add_strict_left F HV s _ _ _ hm'v
  have hbv := lenBit_at_new F HV s v m Hv.1 hm'v
  have hbit (t : M.Num) (Ht : Pow2M M t) (ht : strict M t v) : LenBitM M t n ↔ LenBitM M t m := by
    change LenBitM M t (M.add m v) ↔ _
    rw [← mul_one F HV s v]
    exact lenBit_add_power F HV s t v m Ht Hv ht M.one
  have huV : strict M u v := by
    have h1 : strict M M.one u := by
      refine ⟨hu1,?_⟩
      intro he
      rw [← he,← nv_one F HV s] at hu2
      exact (nv_strict F 1 2 (by decide)).2 (F.B7 _ _ (nv_le F 1 2 (by decide)) hu2)
    have hh := mul_strict F HV s M.one u u h1 Hu.1
    rw [one_mul F HV s] at hh
    exact hh
  have h2v := strict_le_trans F HV s _ _ _ huV (le_refl F _)
  have ht2v : strict M (nv M 2) v := le_strict_trans F HV s _ _ _ hu2 huV
  have h1v := le_strict_trans F HV s _ _ _ hu1 huV
  have hbu := (hbit u Hu huV).mpr hb
  refine ⟨Hv,n,hn.1,hn,?_,hbv⟩
  refine ⟨fun h=>Hm.1 ((hbit M.one (pow2_one F HV s) h1v).mp h),
    (hbit (nv M 2) (pow2_two F HV s) ht2v).mpr Hm.2.1,?_⟩
  intro t ht ⟨Ht,ht2⟩
  rw [root_rhs_iff F HV s t n ht2]
  have htv : M.le t v := by
    rcases F.B10 t v with h|h
    · exact h
    · by_cases he:t=v
      · subst t; exact le_refl F _
      · have hgap := pow2_gap F HV s v t Hv Ht ⟨h,Ne.symm he⟩
        rw [two_mul F HV s] at hgap
        exact False.elim (hn.2 (F.B7 _ _ hn.1 (le_trans F HV s _ _ _ hgap ht)))
  by_cases hEq:t=v
  · subst t
    exact ⟨fun _=>⟨u,Hu,rfl,hbu⟩,fun _=>hbv⟩
  · have htv' : strict M t v := ⟨htv,hEq⟩
    rw [hbit t Ht htv']
    by_cases htu : M.le t u
    · have htm := le_trans F HV s _ _ _ htu (lenBit_lt_double F HV s _ _ hb)
      rw [mask_at_pow4 F HV s m t Hm htm Ht ht2]
      constructor
      · rintro ⟨a,ha,he,hba⟩
        have har := root_proper F HV s t a ht2 ha he
        exact ⟨a,ha,he,(hbit a ha (strict_le_trans F HV s _ _ _ har htv)).mpr hba⟩
      · rintro ⟨a,ha,he,hba⟩
        have har := root_proper F HV s t a ht2 ha he
        exact ⟨a,ha,he,(hbit a ha (strict_le_trans F HV s _ _ _ har htv)).mp hba⟩
    · have hut : strict M u t := ⟨(F.B10 u t).resolve_right htu,fun he=>htu (he ▸ le_refl F _)⟩
      have hgap := pow2_gap F HV s u t Hu Ht hut
      have hnobit : ¬LenBitM M t m := by
        intro h
        have htm := lenBit_lt_double F HV s t m h
        rw [← two_mul F HV s] at hm'
        exact hm'.2 (F.B7 _ _ hm'.1 (le_trans F HV s _ _ _ hgap htm))
      constructor
      · intro h; exact False.elim (hnobit h)
      · rintro ⟨a,ha,he,hba⟩
        have har := root_proper F HV s t a ht2 ha he
        have haU : strict M a u := by
          have h : ¬M.le u a := by
            intro h
            have hh := square_mono F HV s _ _ h
            rw [← he] at hh
            exact htv'.2 (F.B7 _ _ htv'.1 hh)
          exact ⟨(F.B10 a u).resolve_right h,fun he=>h (he ▸ le_refl F _)⟩
        have hba' := (hbit a ha (strict_le_trans F HV s _ _ _ har htv)).mp hba
        have hspacing := mask_spacing F HV s m a u Hm ha Hu hba' hb haU
        rw [← he] at hspacing
        exact False.elim (htu hspacing)

theorem ppow2_square_iff (u : M.Num) : PPow2M M u ↔ PPow2M M (M.mul u u) :=
  ⟨ppow2_square_up F HV s u,ppow2_square_down F HV s u⟩

end ATGPaperIIICNBarePPow
#print axioms ATGPaperIIICNBarePPow.pow2_two
#print axioms ATGPaperIIICNBarePPow.selected_two_le
#print axioms ATGPaperIIICNBarePPow.root_rhs_iff
#print axioms ATGPaperIIICNBarePPow.mask_truncate
#print axioms ATGPaperIIICNBarePPow.pow2_factor
#print axioms ATGPaperIIICNBarePPow.ppow2_square_down
#print axioms ATGPaperIIICNBarePPow.ppow2_square_up
#print axioms ATGPaperIIICNBarePPow.ppow2_square_iff
