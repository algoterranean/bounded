import PaperIIICNBarePPow

namespace ATGPaperIIICNBareRecords
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBarePPow

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem ppow2_root (t : M.Num) (H : PPow2M M t) (ht : strict M (nv M 4) t) :
    ∃ u,PPow2M M u ∧ M.le (nv M 4) u ∧ strict M u t ∧ t=M.mul u u := by
  obtain ⟨Hp,m,hm,hm',Hm,hb⟩ := H
  have ht2 := strict_le_trans F HV s _ _ _ (nv_strict F 2 4 (by decide)) ht.1
  obtain ⟨a,Ha,he,hba⟩ := (mask_at_pow4 F HV s m t Hm (lenBit_lt_double F HV s _ _ hb) Hp ht2).mp hb
  have hpa := mask_truncate F HV s m a Hm Ha hba
  have h2a := selected_two_le F HV s m a Hm Ha hba
  have h2a' : strict M (nv M 2) a := by
    refine ⟨h2a,?_⟩
    intro h; rw [← h,nv_mul F] at he
    exact ht.2 he.symm
  have h4 := pow2_gap F HV s (nv M 2) a (pow2_two F HV s) Ha h2a'
  rw [nv_mul F] at h4
  exact ⟨a,hpa,h4,root_proper F HV s t a ht2 Ha he,he⟩

theorem sq_le_cancel (a b : M.Num) (h : M.le (M.mul a a) (M.mul b b)) : M.le a b := by
  rcases F.B10 a b with h'|h'
  · exact h'
  · by_cases he:a=b
    · subst b; exact le_refl F _
    · have hh := square_strict F HV s b a ⟨h',Ne.symm he⟩
      exact False.elim (hh.2 (F.B7 _ _ hh.1 h))

structure Rec (M : Model) (y a b t : M.Num) : Prop where
  terminal : PPow2M M t
  upper : M.le t (M.mul y y)
  startA : ExtM M (nv M 4) a M.one
  startB : ExtM M (nv M 4) b (nv M 2)
  step : ∀ u,M.le u y→(M.le (nv M 4) u ∧ PPow2M M u)→StepM M u a b

theorem rec_step_before (y a b t u : M.Num) (R : Rec M y a b t)
    (Hu : PPow2M M u) (h4 : M.le (nv M 4) u) (hut : strict M u t) :
    StepM M u a b :=
  R.step u (sq_le_cancel F HV s _ _ (le_trans F HV s _ _ _ (ppow2_gap F HV s u t Hu R.terminal hut) R.upper))
    ⟨h4,Hu⟩

omit F HV s in
theorem ext_qlimit (u z v : M.Num) (H : ExtM M u z v) : M.le v u := (ext_lt M u z v H).1

theorem prefix_next (u a b d e : M.Num) (H : StepM M u a b)
    (hD : ExtM M u a d) (hE : ExtM M (M.mul u u) a e) :
    e=M.add d d ∨ e=suc M (M.add d d) := by
  obtain ⟨a0,_,b0,_,a1,_,b1,_,ha0,hb0,ha1,hb1,hs⟩ := H
  have hd := ext_unique F HV s _ _ _ _ ha0 hD
  have he := ext_unique F HV s _ _ _ _ ha1 hE
  subst a0; subst a1
  exact hs.elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)

theorem pref_step_compare (a b c d : M.Num) (h : strict M a (M.add b b))
    (hc : c=M.add a a ∨ c=suc M (M.add a a))
    (hd : d=M.add b b ∨ d=suc M (M.add b b)) : strict M c (M.add d d) := by
  have h1 := suc_le_of_strict F _ _ h
  have ha := add_le_add_right F HV s _ _ a h1
  have hb := add_strict_left F HV s _ _ (M.add b b) h
  have ha' : strict M (M.add (suc M a) a) (M.add (M.add b b) (M.add b b)) :=
    le_strict_trans F HV s _ _ _ ha hb
  have hh : M.le c (M.add (suc M a) a) := by
    rcases hc with he|he
    · rw [he]; exact add_le_add_right F HV s _ _ _ (le_suc F _ _ (le_refl F _))
    · rw [he,suc_add F HV s]; exact le_refl F _
  have hd' : M.le (M.add b b) d := by
    rcases hd with h|h
    · rw [h]; exact le_refl F _
    · rw [h]; exact le_suc F _ _ (le_refl F _)
  have hdd := le_trans F HV s _ _ _ (add_le_add_right F HV s _ _ (M.add b b) hd')
    (add_le_add_left F HV s _ _ d hd')
  exact strict_le_trans F HV s _ _ _ (le_strict_trans F HV s _ _ _ hh ha') hdd

theorem common_prefix_ratio (y a b t y' a' b' t' u d e : M.Num)
    (R : Rec M y a b t) (S : Rec M y' a' b' t') (Hu : PPow2M M u)
    (h4 : M.le (nv M 4) u) (hut : M.le u t) (hut' : M.le u t')
    (hd : ExtM M u a d) (he : ExtM M u a' e) :
    strict M d (M.add e e) := by
  let p := (imp (and (ppow2 (free 0)) (and (le (numeral 4) (free 0))
    (and (le (free 0) (free 1)) (le (free 0) (free 2)))))
    (all (free 0) fun d=>all (free 0) fun e=>imp
      (and (ext (free 0) (free 3) d) (ext (free 0) (free 4) e)) (lt d (add e e)))) 0
  let ns : NEnv M := fun i=>if i=0 then t else if i=1 then t' else if i=2 then a else a'
  have H (u : M.Num) : Eval M (push u ns) s p ↔
    PPow2M M u→M.le (nv M 4) u→M.le u t→M.le u t'→∀ d,M.le d u→∀ e,M.le e u→
    ExtM M u a d→ExtM M u a' e→strict M d (M.add e e) := by
    simp [p,ns,ppow2,PPow2M,mask,MaskM,pow2,Pow2M,pow4,Pow4M,lenBit,LenBitM,
      sqrtRel,SqrtM,rem,RemM,divides,DvdM,qr,QRM,ext,ExtM,sq,dbl,all,existsN,free,eq,le,lt,imp,iff,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,
      Eval,evalTerm,push,evalNatTerm_generic,nv,suc,strict,and_imp,iff_iff_implies_and_implies]
  have hh := strong_induction F HV s p ns u (by
    intro z IH
    apply (H z).mpr
    intro Hz hz4 hzt hzt' c hc f hf hC hF
    by_cases hz : z=nv M 4
    · subst z
      have hc := ext_unique F HV s _ _ _ _ hC R.startA
      have hf := ext_unique F HV s _ _ _ _ hF S.startA
      rw [hc,hf,← nv_one F HV s,nv_add F]
      exact nv_strict F 1 2 (by decide)
    · obtain ⟨v,Hv,hv4,hvz,hzEq⟩ := ppow2_root F HV s z Hz ⟨hz4,Ne.symm hz⟩
      have hvt := strict_le_trans F HV s _ _ _ hvz hzt
      have hvt' := strict_le_trans F HV s _ _ _ hvz hzt'
      have hr := rec_step_before F HV s y a b t v R Hv hv4 hvt
      have hs := rec_step_before F HV s y' a' b' t' v S Hv hv4 hvt'
      obtain ⟨d,hd0⟩ := ext_total F HV s v a Hv.1.1
      obtain ⟨e,he0⟩ := ext_total F HV s v a' Hv.1.1
      have hcomp := (H v).mp (IH v hvz) Hv hv4 hvt.1 hvt'.1 d (ext_qlimit _ _ _ hd0)
        e (ext_qlimit _ _ _ he0) hd0 he0
      rw [hzEq] at hC hF
      exact pref_step_compare F HV s d e c f hcomp
        (prefix_next F HV s v a b d c hr hd0 hC) (prefix_next F HV s v a' b' e f hs he0 hF))
  exact (H u).mp hh Hu h4 hut hut' d (ext_qlimit _ _ _ hd) e (ext_qlimit _ _ _ he) hd he

theorem prefix_monotone (y a b t u v d e : M.Num) (R : Rec M y a b t)
    (Hu : PPow2M M u) (Hv : PPow2M M v) (h4 : M.le (nv M 4) u)
    (huv : M.le u v) (hvt : M.le v t) (hd : ExtM M u a d) (he : ExtM M v a e) :
    M.le d e := by
  let p := (imp (and (ppow2 (free 0)) (and (le (free 1) (free 0)) (le (free 0) (free 2))))
    (all (free 0) fun e=>imp (ext (free 0) (free 3) e) (le (free 4) e))) 0
  let ns : NEnv M := fun i=>if i=0 then u else if i=1 then t else if i=2 then a else d
  have H (v : M.Num) : Eval M (push v ns) s p ↔
    PPow2M M v→M.le u v→M.le v t→∀ e,M.le e v→ExtM M v a e→M.le d e := by
    simp [p,ns,ppow2,PPow2M,mask,MaskM,pow2,Pow2M,pow4,Pow4M,lenBit,LenBitM,
      sqrtRel,SqrtM,rem,RemM,divides,DvdM,qr,QRM,ext,ExtM,sq,dbl,all,existsN,free,eq,le,lt,imp,iff,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,
      Eval,evalTerm,push,evalNatTerm_generic,nv,suc,strict,and_imp,iff_iff_implies_and_implies]
  have hh := strong_induction F HV s p ns v (by
    intro z IH
    apply (H z).mpr
    intro Hz huz hzt f hf hF
    by_cases hz:z=u
    · subst z
      rw [ext_unique F HV s _ _ _ _ hd hF]
      exact le_refl F _
    · have huz' : strict M u z := ⟨huz,Ne.symm hz⟩
      have hz4 := le_strict_trans F HV s _ _ _ h4 huz'
      obtain ⟨w,Hw,hw4,hwz,hzEq⟩ := ppow2_root F HV s z Hz hz4
      have huw : M.le u w := by
        rcases F.B10 u w with h|h
        · exact h
        · by_cases he:u=w
          · subst w; exact le_refl F _
          · have hh := ppow2_gap F HV s w u Hw Hu ⟨h,Ne.symm he⟩
            rw [← hzEq] at hh
            exact False.elim (huz'.2 (F.B7 _ _ huz'.1 hh))
      have hwt := strict_le_trans F HV s _ _ _ hwz hzt
      obtain ⟨g,hg⟩ := ext_total F HV s w a Hw.1.1
      have hle := (H w).mp (IH w hwz) Hw huw hwt.1 g (ext_qlimit _ _ _ hg) hg
      have hr := rec_step_before F HV s y a b t w R Hw hw4 hwt
      rw [hzEq] at hF
      have hn := prefix_next F HV s w a b g f hr hg hF
      have hgf : M.le g f := by
        rcases hn with hn|hn
        · rw [hn]; exact F.B8 _ _
        · rw [hn]; exact le_suc F _ _ (F.B8 _ _)
      exact le_trans F HV s _ _ _ hle hgf)
  exact (H v).mp hh Hv huv hvt e (ext_qlimit _ _ _ he) he

theorem terminals_equal (y a b t y' a' b' t' x : M.Num)
    (R : Rec M y a b t) (S : Rec M y' a' b' t')
    (h4 : M.le (nv M 4) t) (h4' : M.le (nv M 4) t')
    (hA : ExtM M t a x) (hA' : ExtM M t' a' x) : t=t' := by
  have impossible (y a b t y' a' b' t' : M.Num)
      (R : Rec M y a b t) (S : Rec M y' a' b' t') (h4 : M.le (nv M 4) t)
      (hA : ExtM M t a x) (hA' : ExtM M t' a' x) (h : strict M t t') : False := by
    obtain ⟨e,he⟩ := ext_total F HV s t a' R.terminal.1.1
    have hratio := common_prefix_ratio F HV s y a b t y' a' b' t' t x e R S R.terminal h4
      (le_refl F _) h.1 hA he
    have hsq := ppow2_gap F HV s t t' R.terminal S.terminal h
    have Hsq := ppow2_square_up F HV s t R.terminal
    obtain ⟨f,hf⟩ := ext_total F HV s (M.mul t t) a' Hsq.1.1
    have hs := rec_step_before F HV s y' a' b' t' t S R.terminal h4 h
    have hn := prefix_next F HV s t a' b' e f hs he hf
    have hef : M.le (M.add e e) f := by
      rcases hn with h|h
      · rw [h]; exact le_refl F _
      · rw [h]; exact le_suc F _ _ (le_refl F _)
    have ht4 : M.le (nv M 4) (M.mul t t) := le_trans F HV s _ _ _ h4
      (mul_le_of_pos_left F HV s t t R.terminal.1.1)
    have hle := prefix_monotone F HV s y' a' b' t' (M.mul t t) t' f x S Hsq S.terminal ht4
      hsq (le_refl F _) hf hA'
    exact hratio.2 (F.B7 _ _ hratio.1 (le_trans F HV s _ _ _ hef hle))
  by_cases he:t=t'
  · exact he
  · rcases F.B10 t t' with h|h
    · exact False.elim (impossible y a b t y' a' b' t' R S h4 hA hA' ⟨h,he⟩)
    · exact False.elim (impossible y' a' b' t' y a b t S R h4' hA' hA ⟨h,Ne.symm he⟩)

theorem step_recover (u a b d e : M.Num) (H : StepM M u a b)
    (hD : ExtM M (M.mul u u) a d) (hE : ExtM M (M.mul u u) b e) :
    ∃ a0 b0 r,ExtM M u a a0 ∧ ExtM M u b b0 ∧ QRM M d (nv M 2) a0 r ∧
      ((r=M.zero ∧ e=M.mul b0 b0) ∨ (r=M.one ∧ e=M.add (M.mul b0 b0) (M.mul b0 b0))) := by
  obtain ⟨a0,_,b0,_,a1,_,b1,_,ha0,hb0,ha1,hb1,hs⟩ := H
  have ha := ext_unique F HV s _ _ _ _ ha1 hD
  have hb := ext_unique F HV s _ _ _ _ hb1 hE
  subst a1; subst b1
  rcases hs with ⟨hd,he⟩|⟨hd,he⟩
  · exact ⟨a0,b0,M.zero,ha0,hb0,⟨by rw [F.B3,two_mul F HV s,hd],two_positive F⟩,Or.inl ⟨rfl,he⟩⟩
  · exact ⟨a0,b0,M.one,ha0,hb0,⟨by rw [two_mul F HV s,hd]; rfl,
      by rw [← nv_one F HV s]; exact nv_strict F 1 2 (by decide)⟩,Or.inr ⟨rfl,he⟩⟩

theorem common_prefix_value (y a b t y' a' b' t' u d e f : M.Num)
    (R : Rec M y a b t) (S : Rec M y' a' b' t') (Hu : PPow2M M u)
    (h4 : M.le (nv M 4) u) (hut : M.le u t) (hut' : M.le u t')
    (hd : ExtM M u a d) (hd' : ExtM M u a' d)
    (he : ExtM M u b e) (hf : ExtM M u b' f) : e=f := by
  let p := (imp (and (ppow2 (free 0)) (and (le (numeral 4) (free 0))
    (and (le (free 0) (free 1)) (le (free 0) (free 2)))))
    (all (free 0) fun d=>all (free 0) fun e=>all (free 0) fun f=>imp
      (and (ext (free 0) (free 3) d) (and (ext (free 0) (free 4) d)
        (and (ext (free 0) (free 5) e) (ext (free 0) (free 6) f)))) (eq e f))) 0
  let ns : NEnv M := fun i=>if i=0 then t else if i=1 then t' else if i=2 then a else if i=3 then a' else if i=4 then b else b'
  have H (u : M.Num) : Eval M (push u ns) s p ↔
    PPow2M M u→M.le (nv M 4) u→M.le u t→M.le u t'→
    ∀ d,M.le d u→∀ e,M.le e u→∀ f,M.le f u→
    ExtM M u a d→ExtM M u a' d→ExtM M u b e→ExtM M u b' f→e=f := by
    simp [p,ns,ppow2,PPow2M,mask,MaskM,pow2,Pow2M,pow4,Pow4M,lenBit,LenBitM,
      sqrtRel,SqrtM,rem,RemM,divides,DvdM,qr,QRM,ext,ExtM,sq,dbl,all,existsN,free,eq,le,lt,imp,iff,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,
      Eval,evalTerm,push,evalNatTerm_generic,nv,suc,strict,and_imp,iff_iff_implies_and_implies]
  have hh := strong_induction F HV s p ns u (by
    intro z IH
    apply (H z).mpr
    intro Hz hz4 hzt hzt' c hc g hg f hf hC hC' hG hF
    by_cases hz : z=nv M 4
    · subst z
      exact (ext_unique F HV s _ _ _ _ hG R.startB).trans (ext_unique F HV s _ _ _ _ hF S.startB).symm
    · obtain ⟨v,Hv,hv4,hvz,hzEq⟩ := ppow2_root F HV s z Hz ⟨hz4,Ne.symm hz⟩
      have hvt := strict_le_trans F HV s _ _ _ hvz hzt
      have hvt' := strict_le_trans F HV s _ _ _ hvz hzt'
      have hr := rec_step_before F HV s y a b t v R Hv hv4 hvt
      have hs := rec_step_before F HV s y' a' b' t' v S Hv hv4 hvt'
      rw [hzEq] at hC hC' hG hF
      obtain ⟨d0,e0,r,hd0,he0,hqr,hg'⟩ := step_recover F HV s v a b c g hr hC hG
      obtain ⟨d1,f0,r',hd1,hf0,hqr',hf'⟩ := step_recover F HV s v a' b' c f hs hC' hF
      obtain ⟨hdEq,hrEq⟩ := qr_unique F HV s c (nv M 2) d0 r d1 r' hqr hqr'
      subst d1; subst r'
      have hEq := (H v).mp (IH v hvz) Hv hv4 hvt.1 hvt'.1 d0 (ext_qlimit _ _ _ hd0)
        e0 (ext_qlimit _ _ _ he0) f0 (ext_qlimit _ _ _ hf0) hd0 hd1 he0 hf0
      subst f0
      rcases hg' with ⟨hr,hg'⟩|⟨hr,hg'⟩ <;> rcases hf' with ⟨hr',hf'⟩|⟨hr',hf'⟩
      · exact hg'.trans hf'.symm
      · exact False.elim ((one_positive F HV s).2 (hr.symm.trans hr'))
      · exact False.elim ((one_positive F HV s).2 (hr'.symm.trans hr))
      · exact hg'.trans hf'.symm)
  exact (H u).mp hh Hu h4 hut hut' d (ext_qlimit _ _ _ hd) e (ext_qlimit _ _ _ he)
    f (ext_qlimit _ _ _ hf) hd hd' he hf

theorem cn_functional (x y y' : M.Num) (H : Rel M cnExp s x y) (K : Rel M cnExp s x y') : y=y' := by
  have h := (cnExp_eval_model M x y s).mp H
  have k := (cnExp_eval_model M x y' s).mp K
  by_cases hx:x=M.zero
  · subst x
    exact ((cn_zero_exact y).mp h).trans ((cn_zero_exact y').mp k).symm
  · rcases h with ⟨he,_⟩|⟨a,_,b,_,_,_,_,hy,hA,hB,hstep,t,ht,Ht,hD,hE⟩
    · exact False.elim (hx he)
    rcases k with ⟨he,_⟩|⟨a',_,b',_,_,_,_,hy',hA',hB',hstep',t',ht',Ht',hD',hE'⟩
    · exact False.elim (hx he)
    let R : Rec M y a b t := ⟨Ht,ht,hA,hB,hstep⟩
    let S : Rec M y' a' b' t' := ⟨Ht',ht',hA',hB',hstep'⟩
    have h2t : strict M (nv M 2) t := strict_le_trans F HV s _ _ _ (by
      have h2 := suc_le_of_strict F _ _ hy
      rw [← nv_two F HV s] at h2
      exact le_strict_trans F HV s _ _ _ h2 (ext_lt M _ _ _ hE)) (le_refl F _)
    have h2t' : strict M (nv M 2) t' := by
      have h2 := suc_le_of_strict F _ _ hy'
      rw [← nv_two F HV s] at h2
      exact le_strict_trans F HV s _ _ _ h2 (ext_lt M _ _ _ hE')
    have h4 := pow2_gap F HV s _ _ (pow2_two F HV s) Ht.1 h2t
    have h4' := pow2_gap F HV s _ _ (pow2_two F HV s) Ht'.1 h2t'
    rw [nv_mul F] at h4 h4'
    have he := terminals_equal F HV s y a b t y' a' b' t' x R S h4 h4' hD hD'
    subst t'
    exact common_prefix_value F HV s y a b t y' a' b' t t x y y' R S Ht h4
      (le_refl F _) (le_refl F _) hD hD' hE hE'

theorem record_pow2_value (y a b t u e : M.Num) (R : Rec M y a b t)
    (Hu : PPow2M M u) (h4 : M.le (nv M 4) u) (hut : M.le u t) (he : ExtM M u b e) :
    Pow2M M e := by
  let p := (imp (and (ppow2 (free 0)) (and (le (numeral 4) (free 0)) (le (free 0) (free 1))))
    (all (free 0) fun e=>imp (ext (free 0) (free 2) e) (pow2 e))) 0
  let ns:=pairEnv t b
  have H (u : M.Num) : Eval M (push u ns) s p ↔
    PPow2M M u→M.le (nv M 4) u→M.le u t→∀ e,M.le e u→ExtM M u b e→Pow2M M e := by
    simp [p,ns,pairEnv,ppow2,PPow2M,mask,MaskM,pow2,Pow2M,pow4,Pow4M,lenBit,LenBitM,
      sqrtRel,SqrtM,rem,RemM,divides,DvdM,qr,QRM,ext,ExtM,sq,dbl,all,existsN,free,eq,le,lt,imp,iff,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,
      Eval,evalTerm,push,evalNatTerm_generic,nv,suc,strict,and_imp,iff_iff_implies_and_implies]
  have hh := strong_induction F HV s p ns u (by
    intro z IH
    apply (H z).mpr
    intro Hz hz4 hzt e he' hE
    by_cases hz:z=nv M 4
    · subst z
      rw [ext_unique F HV s _ _ _ _ hE R.startB]
      exact pow2_two F HV s
    · obtain ⟨v,Hv,hv4,hvz,hzEq⟩ := ppow2_root F HV s z Hz ⟨hz4,Ne.symm hz⟩
      have hvt := strict_le_trans F HV s _ _ _ hvz hzt
      obtain ⟨a0,_,b0,_,a1,_,b1,_,ha0,hb0,ha1,hb1,hs⟩ := rec_step_before F HV s y a b t v R Hv hv4 hvt
      have hp := (H v).mp (IH v hvz) Hv hv4 hvt.1 b0 (ext_qlimit _ _ _ hb0) hb0
      rw [hzEq] at hE
      have hEq := ext_unique F HV s _ _ _ _ hE hb1
      subst e
      rcases hs with ⟨_,h⟩|⟨_,h⟩
      · rw [h]; exact pow2_mul F HV s _ _ hp hp
      · rw [h,← two_mul F HV s]; exact (pow2_double_iff F HV s _).mp (pow2_mul F HV s _ _ hp hp))
  exact (H u).mp hh Hu h4 hut e (ext_qlimit _ _ _ he) he

theorem cn_image_pow2 (x y : M.Num) (H : Rel M cnExp s x y) : Pow2M M y := by
  rcases (cnExp_eval_model M x y s).mp H with ⟨_,rfl⟩|⟨a,_,b,_,_,_,_,hy,hA,hB,hstep,t,ht,Ht,hD,hE⟩
  · exact pow2_one F HV s
  · let R : Rec M y a b t := ⟨Ht,ht,hA,hB,hstep⟩
    have h2 := suc_le_of_strict F _ _ hy
    rw [← nv_two F HV s] at h2
    have h2t := le_strict_trans F HV s _ _ _ h2 (ext_lt M _ _ _ hE)
    have h4 := pow2_gap F HV s _ _ (pow2_two F HV s) Ht.1 h2t
    rw [nv_mul F] at h4
    exact record_pow2_value F HV s y a b t t y R Ht h4 (le_refl F _) hE

end ATGPaperIIICNBareRecords
#print axioms ATGPaperIIICNBareRecords.ppow2_root
#print axioms ATGPaperIIICNBareRecords.sq_le_cancel
#print axioms ATGPaperIIICNBareRecords.rec_step_before
#print axioms ATGPaperIIICNBareRecords.ext_qlimit
#print axioms ATGPaperIIICNBareRecords.prefix_next
#print axioms ATGPaperIIICNBareRecords.pref_step_compare
#print axioms ATGPaperIIICNBareRecords.common_prefix_ratio
#print axioms ATGPaperIIICNBareRecords.prefix_monotone
#print axioms ATGPaperIIICNBareRecords.terminals_equal
#print axioms ATGPaperIIICNBareRecords.step_recover
#print axioms ATGPaperIIICNBareRecords.common_prefix_value
#print axioms ATGPaperIIICNBareRecords.cn_functional
#print axioms ATGPaperIIICNBareRecords.record_pow2_value
#print axioms ATGPaperIIICNBareRecords.cn_image_pow2
