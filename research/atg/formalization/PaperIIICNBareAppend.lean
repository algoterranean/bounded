import PaperIIICNBareInverse

namespace ATGPaperIIICNBareAppend
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBarePPow ATGPaperIIICNBareRecords ATGPaperIIICNBareInverse

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem ext_add_square_multiple (u z v k : M.Num) (H : ExtM M u z v) :
    ExtM M u (M.add z (M.mul (M.mul u u) k)) v := by
  obtain ⟨q,hq,r,hr,Hqr,Hrem⟩ := H
  have Hqr' : QRM M (M.add z (M.mul (M.mul u u) k)) u (M.add q (M.mul u k)) r := by
    refine ⟨?_,Hqr.2⟩
    rw [Hqr.1,mul_add F HV s,← mul_assoc F HV s u u k,
      add_assoc F HV s (M.mul u q),add_comm F HV s r,← add_assoc F HV s]
  obtain ⟨q',hq',Hqr''⟩ := rem_build F HV s _ _ _ _ Hqr'
  have hEq := (qr_unique F HV s _ _ _ _ _ _ Hqr' Hqr'').1
  exact ⟨M.add q (M.mul u k),hEq.symm ▸ hq',r,hr,Hqr',rem_add_multiple F HV s q u v k Hrem⟩

theorem ext_add_square_multiple_iff (u z v k : M.Num) (hu : strict M M.zero u) :
    ExtM M u (M.add z (M.mul (M.mul u u) k)) v ↔ ExtM M u z v := by
  constructor
  · intro H
    obtain ⟨v',H'⟩ := ext_total F HV s u z hu
    have hEq := ext_unique F HV s _ _ _ _ H (ext_add_square_multiple F HV s _ _ _ _ H')
    exact hEq.symm ▸ H'
  · exact ext_add_square_multiple F HV s _ _ _ _

theorem ext_add_higher_slot (u t z v k : M.Num) (Hu : PPow2M M u) (Ht : PPow2M M t)
    (hut : M.le u t) :
    ExtM M u (M.add z (M.mul (M.mul t t) k)) v ↔ ExtM M u z v := by
  have hD := pow2_divides F HV s (M.mul u u) (M.mul t t)
    (ppow2_square_up F HV s u Hu).1 (ppow2_square_up F HV s t Ht).1
    (square_mono F HV s u t hut)
  obtain ⟨q,_,he⟩ := hD
  rw [← he,mul_assoc F HV s]
  exact ext_add_square_multiple_iff F HV s u z v _ Hu.1.1

theorem ext_append (w a v : M.Num) (ha : strict M a w) (hv : strict M v w) :
    ExtM M w (M.add a (M.mul w v)) v := by
  have hQR : QRM M (M.add a (M.mul w v)) w v a := ⟨add_comm F HV s _ _,ha⟩
  obtain ⟨q,hq,hqr⟩ := rem_build F HV s _ _ _ _ hQR
  have hqv := (qr_unique F HV s _ _ _ _ _ _ hQR hqr).1
  exact ⟨v,hqv.symm ▸ hq,a,ha.1,hQR,rem_build F HV s v w M.zero v
    ⟨by rw [F.B5,zero_add F HV s],hv⟩⟩

theorem append_bound (w a v : M.Num) (ha : strict M a w) (hv : strict M v w) :
    strict M (M.add a (M.mul w v)) (M.mul w w) := by
  have h1 := add_strict_left F HV s a w (M.mul w v) ha
  rw [add_comm F HV s (M.mul w v) a,← F.B6] at h1
  exact strict_le_trans F HV s _ _ _ h1 (mul_mono_left F HV s _ _ _ (suc_le_of_strict F _ _ hv))

theorem ppow2_two : PPow2M M (nv M 2) := by
  have hb : LenBitM M (nv M 2) (nv M 2) := by
    have hh := lenBit_at_new F HV s (nv M 2) M.zero (two_positive F) (two_positive F)
    rwa [zero_add F HV s] at hh
  have hm : MaskM M (nv M 2) := by
    refine ⟨?_,hb,?_⟩
    · intro h
      obtain ⟨q,r,hq,hr⟩ := (lenBit_iff_odd_quotient F HV s M.one (nv M 2) (one_positive F HV s)).mp h
      have hqr : QRM M (nv M 2) M.one (nv M 2) M.zero :=
        ⟨by rw [one_mul F HV s,F.B3],one_positive F HV s⟩
      have he := (qr_unique F HV s _ _ _ _ _ _ hq hqr).1
      have hrem : RemM M (nv M 2) (nv M 2) M.zero := rem_numeral F HV s 2 2 1 0 (by decide) (by decide)
      have hEq := rem_unique F HV s (nv M 2) (nv M 2) M.one M.zero (he ▸ hr) hrem
      exact (one_positive F HV s).2 hEq.symm
    · intro t ht ⟨_,ht2⟩
      exact False.elim (ht2.2 (F.B7 _ _ ht2.1 ht))
  refine ⟨pow2_two F HV s,nv M 2,?_,?_,hm,hb⟩
  · rw [nv_add F]; exact nv_le F 2 4 (by decide)
  · rw [nv_add F]; exact nv_strict F 2 4 (by decide)

theorem ppow2_four : PPow2M M (nv M 4) := by
  have h := ppow2_square_up F HV s (nv M 2) (ppow2_two F HV s)
  rwa [nv_mul F] at h

/-- Normal form with an actual terminal marker and codes below its squared
    slot width. The local record is unchanged from the published graph. -/
structure Normal (M : Model) (x y a b t : M.Num) : Prop where
  xBound : M.le x y
  xpos : strict M M.zero x
  ypos : strict M M.one y
  t4 : M.le (nv M 4) t
  tAbove : strict M y t
  hist : Rec M y a b t
  aBound : strict M a (M.mul t t)
  bBound : strict M b (M.mul t t)
  endA : ExtM M t a x
  endB : ExtM M t b y

theorem normal_graph (x y a b t : M.Num) (H : Normal M x y a b t) : Rel M cnExp s x y := by
  apply (cnExp_eval_model M x y s).mpr
  have hh := square_mono F HV s _ _ H.hist.upper
  have ha := strict_le_trans F HV s _ _ _ H.aBound hh
  have hb := strict_le_trans F HV s _ _ _ H.bBound hh
  exact Or.inr ⟨a,ha.1,b,hb.1,ha,hb,H.xpos,H.ypos,H.hist.startA,H.hist.startB,H.hist.step,
    t,H.hist.upper,H.hist.terminal,H.endA,H.endB⟩

theorem normal_base : Normal M M.one (nv M 2) (nv M 4) (nv M 8) (nv M 4) := by
  have hp := nv_strict F 0 4 (by decide)
  have hA := ext_append F HV s (nv M 4) M.zero M.one hp
    (by rw [← nv_one F HV s]; exact nv_strict F 1 4 (by decide))
  rw [mul_one F HV s,zero_add F HV s] at hA
  have hB := ext_append F HV s (nv M 4) M.zero (nv M 2) hp (nv_strict F 2 4 (by decide))
  rw [nv_mul F,zero_add F HV s] at hB
  refine ⟨?_,one_positive F HV s,?_,le_refl F _,nv_strict F 2 4 (by decide),?_,?_,?_,hA,hB⟩
  · rw [← nv_one F HV s]; exact nv_le F 1 2 (by decide)
  · rw [← nv_one F HV s]; exact nv_strict F 1 2 (by decide)
  · refine ⟨ppow2_four F HV s,?_,hA,hB,?_⟩
    · rw [nv_mul F]; exact le_refl F _
    · intro u hu ⟨h4,_⟩
      exact False.elim ((nv_strict F 2 4 (by decide)).2 (F.B7 _ _ (nv_le F 2 4 (by decide)) (le_trans F HV s _ _ _ h4 hu)))
  · rw [nv_mul F]; exact nv_strict F 4 16 (by decide)
  · rw [nv_mul F]; exact nv_strict F 8 16 (by decide)

/-- Append a literal prefix bit and square/double-square its represented power. -/
def nextX (M : Model) (x : M.Num) (bit : Bool) : M.Num :=
  if bit then suc M (M.add x x) else M.add x x
def nextY (M : Model) (y : M.Num) (bit : Bool) : M.Num :=
  if bit then M.add (M.mul y y) (M.mul y y) else M.mul y y

theorem normal_append (x y a b t : M.Num) (H : Normal M x y a b t) (bit : Bool) :
    Normal M (nextX M x bit) (nextY M y bit)
      (M.add a (M.mul (M.mul t t) (nextX M x bit)))
      (M.add b (M.mul (M.mul t t) (nextY M y bit))) (M.mul t t) := by
  let X := nextX M x bit
  let Y := nextY M y bit
  let U := M.mul t t
  let A := M.add a (M.mul U X)
  let B := M.add b (M.mul U Y)
  have Ht := H.hist.terminal
  have Hy := cn_image_pow2 F HV s x y (normal_graph F HV s x y a b t H)
  have h2y := suc_le_of_strict F _ _ H.ypos
  rw [← nv_two F HV s] at h2y
  have h2yy := mul_mono F HV s _ _ y h2y
  rw [two_mul F HV s] at h2yy
  have hySq : M.le y (M.mul y y) := mul_le_of_pos_left F HV s y y Hy.1
  have h2x := le_trans F HV s _ _ _ (add_le_add_right F HV s _ _ x H.xBound)
    (add_le_add_left F HV s _ _ y H.xBound)
  have hyyY : M.le (M.mul y y) Y := by cases bit <;> simp [Y,nextY,le_refl F,F.B8]
  have hYpos : strict M M.one Y := strict_le_trans F HV s _ _ _ H.ypos (le_trans F HV s _ _ _ hySq hyyY)
  have hXY : M.le X Y := by
    cases bit
    · exact le_trans F HV s _ _ _ h2x h2yy
    · have hh := le_trans F HV s _ _ _ h2x h2yy
      have hpos := mul_pos F HV s y y Hy.1 Hy.1
      have hplus := add_strict_left F HV s M.zero (M.mul y y) (M.mul y y) hpos
      rw [F.B3] at hplus
      exact suc_le_of_strict F _ _ (le_strict_trans F HV s _ _ _ hh hplus)
  have hXpos : strict M M.zero X := by
    have hh := strict_le_trans F HV s _ _ _ H.xpos (F.B8 x x)
    cases bit
    · exact hh
    · exact strict_le_trans F HV s _ _ _ hh (le_suc F _ _ (le_refl F _))
  have htY := le_trans F HV s _ _ _ H.hist.upper hyyY
  have hgap := pow2_gap F HV s y t Hy Ht.1 H.tAbove
  have hYUt : strict M Y U := by
    have hsq := square_mono F HV s _ _ hgap
    have hpos := mul_pos F HV s y y Hy.1 Hy.1
    have h2pos : strict M M.zero (M.add (M.mul y y) (M.mul y y)) :=
      strict_le_trans F HV s _ _ _ hpos (F.B8 _ _)
    have htwo : strict M (M.add (M.mul y y) (M.mul y y))
        (M.mul (M.mul (nv M 2) y) (M.mul (nv M 2) y)) := by
      have he : M.mul (M.mul (nv M 2) y) (M.mul (nv M 2) y)=
        M.add (M.add (M.mul y y) (M.mul y y)) (M.add (M.mul y y) (M.mul y y)) := by
        rw [two_mul F HV s,add_mul F HV s,mul_add F HV s]
      rw [he]
      have hh := add_strict_left F HV s M.zero _ (M.add (M.mul y y) (M.mul y y)) h2pos
      rw [F.B3] at hh
      exact hh
    have hYle : M.le Y (M.add (M.mul y y) (M.mul y y)) := by
      cases bit <;> simp [Y,nextY,F.B8,le_refl F]
    exact strict_le_trans F HV s _ _ _ (le_strict_trans F HV s _ _ _ hYle htwo) hsq
  have hXU := le_strict_trans F HV s _ _ _ hXY hYUt
  have HU := ppow2_square_up F HV s t Ht
  have hUpos := HU.1.1
  have h4U := le_trans F HV s _ _ _ H.t4 (mul_le_of_pos_left F HV s t t Ht.1.1)
  have hUY2 := square_mono F HV s _ _ htY
  have hAend := ext_append F HV s U a X H.aBound hXU
  have hBend := ext_append F HV s U b Y H.bBound hYUt
  have hAfirst : ExtM M (nv M 4) A M.one :=
    (ext_add_higher_slot F HV s _ _ _ _ _ (ppow2_four F HV s) Ht H.t4).mpr H.hist.startA
  have hBfirst : ExtM M (nv M 4) B (nv M 2) :=
    (ext_add_higher_slot F HV s _ _ _ _ _ (ppow2_four F HV s) Ht H.t4).mpr H.hist.startB
  refine ⟨hXY,hXpos,hYpos,h4U,hYUt,⟨HU,hUY2,hAfirst,hBfirst,?_⟩,
    append_bound F HV s U a X H.aBound hXU,append_bound F HV s U b Y H.bBound hYUt,hAend,hBend⟩
  intro u hu ⟨hu4,H_u⟩
  have hut : M.le u t := by
    rcases F.B10 u t with h|h
    · exact h
    · by_cases he:u=t
      · subst u; exact le_refl F _
      · have hh := ppow2_gap F HV s t u Ht H_u ⟨h,Ne.symm he⟩
        exact False.elim (hYUt.2 (F.B7 _ _ hYUt.1 (le_trans F HV s _ _ _ hh hu)))
  by_cases he:u=t
  · subst u
    have hxT := le_trans F HV s _ _ _ H.xBound H.tAbove.1
    refine ⟨x,hxT,y,H.tAbove.1,X,hXU.1,Y,hYUt.1,
      (ext_add_higher_slot F HV s _ _ _ _ _ Ht Ht (le_refl F _)).mpr H.endA,
      (ext_add_higher_slot F HV s _ _ _ _ _ Ht Ht (le_refl F _)).mpr H.endB,hAend,hBend,?_⟩
    cases bit <;> simp [X,Y,nextX,nextY]
  · have hut' : strict M u t := ⟨hut,he⟩
    have hu2t := ppow2_gap F HV s u t H_u Ht hut'
    have huy := sq_le_cancel F HV s _ _ (le_trans F HV s _ _ _ hu2t H.hist.upper)
    obtain ⟨a0,ha0,b0,hb0,a1,ha1,b1,hb1,hA0,hB0,hA1,hB1,hs⟩ := H.hist.step u huy ⟨hu4,H_u⟩
    refine ⟨a0,ha0,b0,hb0,a1,ha1,b1,hb1,
      (ext_add_higher_slot F HV s _ _ _ _ _ H_u Ht hut).mpr hA0,
      (ext_add_higher_slot F HV s _ _ _ _ _ H_u Ht hut).mpr hB0,
      (ext_add_higher_slot F HV s _ _ _ _ _ (ppow2_square_up F HV s u H_u) Ht hu2t).mpr hA1,
      (ext_add_higher_slot F HV s _ _ _ _ _ (ppow2_square_up F HV s u H_u) Ht hu2t).mpr hB1,hs⟩

end ATGPaperIIICNBareAppend
#print axioms ATGPaperIIICNBareAppend.ext_add_square_multiple
#print axioms ATGPaperIIICNBareAppend.ext_add_square_multiple_iff
#print axioms ATGPaperIIICNBareAppend.ext_add_higher_slot
#print axioms ATGPaperIIICNBareAppend.ext_append
#print axioms ATGPaperIIICNBareAppend.append_bound
#print axioms ATGPaperIIICNBareAppend.ppow2_two
#print axioms ATGPaperIIICNBareAppend.ppow2_four
#print axioms ATGPaperIIICNBareAppend.normal_graph
#print axioms ATGPaperIIICNBareAppend.normal_base
#print axioms ATGPaperIIICNBareAppend.normal_append
