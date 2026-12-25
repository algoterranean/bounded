import PaperIIICNBarePow

namespace ATGPaperIIICNBareMask
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare ATGPaperIIICNBarePow

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem rem_build (x m q r : M.Num) (H : QRM M x m q r) : RemM M x m r := by
  have hp := le_strict_trans F HV s _ _ _ (F.B9 _) H.2
  refine ⟨q,?_,H⟩
  have hl := mul_le_of_pos_left F HV s m q hp
  rw [H.1]
  exact le_trans F HV s _ _ _ hl (F.B8 _ _)

theorem rem_add_multiple (x m r q : M.Num) (H : RemM M x m r) :
    RemM M (M.add x (M.mul m q)) m r := by
  obtain ⟨a,_,h⟩ := H
  apply rem_build F HV s _ _ (M.add a q) _
  refine ⟨?_,h.2⟩
  rw [h.1,mul_add F HV s,add_assoc F HV s (M.mul m a),
    add_comm F HV s r (M.mul m q),← add_assoc F HV s]

theorem rem_add_multiple_iff (x m r q : M.Num) (hm : strict M M.zero m) :
    RemM M (M.add x (M.mul m q)) m r ↔ RemM M x m r := by
  constructor
  · intro H
    obtain ⟨r',hr⟩ := rem_total F HV s x m hm
    have hr' := rem_add_multiple F HV s x m r' q hr
    have he := rem_unique F HV s _ _ _ _ H hr'
    exact he.symm ▸ hr
  · exact rem_add_multiple F HV s x m r q

theorem rem_product_reduce (x y m r t : M.Num) (H : RemM M x m r) :
    RemM M (M.mul x y) m t ↔ RemM M (M.mul r y) m t := by
  obtain ⟨q,hq,he,hr⟩ := H
  have hm := le_strict_trans F HV s _ _ _ (F.B9 _) hr
  rw [he,add_mul F HV s,mul_assoc F HV s,add_comm F HV s]
  exact rem_add_multiple_iff F HV s _ _ _ _ hm

theorem rem_square_reduce (x m r t : M.Num) (H : RemM M x m r) :
    RemM M (M.mul x x) m t ↔ RemM M (M.mul r r) m t := by
  rw [rem_product_reduce F HV s x x m r t H,mul_comm F HV s r x,
    rem_product_reduce F HV s x r m r t H]

theorem rem_numeral (a b q r : Nat) (he : a=b*q+r) (hr : r<b) :
    RemM M (nv M a) (nv M b) (nv M r) := by
  apply rem_build F HV s _ _ (nv M q)
  refine ⟨?_,nv_strict F _ _ hr⟩
  rw [nv_mul F,nv_add F,he]

omit HV s in
theorem three_not_even : ¬ DvdM M (nv M 2) (nv M 3) := by
  rintro ⟨q,hq,he⟩
  obtain ⟨j,hj,rfl⟩ := numeral_exhaust F q 3 hq
  rw [nv_mul F] at he
  exact nv_ne F _ _ (by omega) he

theorem pow2_rem3 (x : M.Num) (H : Pow2M M x) :
    RemM M x (nv M 3) M.one ∨ RemM M x (nv M 3) (nv M 2) := by
  obtain ⟨r,hr⟩ := rem_total F HV s x (nv M 3) (nv_strict F 0 3 (by decide))
  obtain ⟨q,hq,he,hlt⟩ := hr
  obtain ⟨j,hj,rfl⟩ := numeral_strict_exhaust F r 3 hlt
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases h with rfl|rfl|rfl
  · change x=M.add (M.mul (nv M 3) q) M.zero at he
    rw [F.B3] at he
    have hD : DvdM M (nv M 3) x := ⟨q,hq,he.symm⟩
    have hq0 : strict M M.zero q := by
      refine ⟨F.B9 _,?_⟩
      intro hh; rw [← hh,F.B5] at he
      exact H.1.2 he.symm
    have hle := mul_mono_left F HV s M.one q (nv M 3) (one_le_positive F HV s q hq0)
    rw [mul_one F HV s,← he] at hle
    have h13 : strict M M.one (nv M 3) := by rw [← nv_one F HV s]; exact nv_strict F 1 3 (by decide)
    exact False.elim (three_not_even F (H.2 _ hle ⟨h13,hD⟩))
  · rw [nv_one F HV s] at he hlt
    exact Or.inl ⟨q,hq,he,hlt⟩
  · exact Or.inr ⟨q,hq,he,hlt⟩

theorem pow2_square_rem3 (x : M.Num) (H : Pow2M M x) : RemM M (M.mul x x) (nv M 3) M.one := by
  rcases pow2_rem3 F HV s x H with h|h
  · apply (rem_square_reduce F HV s x (nv M 3) M.one M.one h).mpr
    rw [one_mul F HV s,← nv_one F HV s]
    exact rem_numeral F HV s 1 3 0 1 (by decide) (by decide)
  · apply (rem_square_reduce F HV s x (nv M 3) (nv M 2) M.one h).mpr
    rw [nv_mul F,← nv_one F HV s]
    exact rem_numeral F HV s 4 3 1 1 (by decide) (by decide)

theorem pow2_double_square_rem3 (x : M.Num) (H : Pow2M M x) :
    RemM M (M.mul (nv M 2) (M.mul x x)) (nv M 3) (nv M 2) := by
  rw [mul_comm F HV s (nv M 2) (M.mul x x)]
  apply (rem_product_reduce F HV s (M.mul x x) (nv M 2) (nv M 3) M.one (nv M 2)
    (pow2_square_rem3 F HV s x H)).mpr
  rw [one_mul F HV s]
  exact rem_numeral F HV s 2 3 0 2 (by decide) (by decide)

theorem pow4_square_iff (x : M.Num) :
    Pow4M M x ↔ ∃ a,M.le a x ∧ Pow2M M a ∧ x=M.mul a a := by
  constructor
  · rintro ⟨hp,hr⟩
    obtain ⟨a,ha,hpa,he|he⟩ := pow2_square_or_double_square F HV s x hp
    · exact ⟨a,ha,hpa,he⟩
    · have hr' := pow2_double_square_rem3 F HV s a hpa
      rw [← he] at hr'
      have hh := rem_unique F HV s x (nv M 3) M.one (nv M 2) hr hr'
      rw [← nv_one F HV s] at hh
      exact False.elim (nv_ne F 1 2 (by decide) hh)
  · rintro ⟨a,ha,hpa,rfl⟩
    exact ⟨pow2_mul F HV s a a hpa hpa,pow2_square_rem3 F HV s a hpa⟩

theorem square_mono (a b : M.Num) (h : M.le a b) : M.le (M.mul a a) (M.mul b b) :=
  le_trans F HV s _ _ _ (mul_mono F HV s _ _ a h) (mul_mono_left F HV s _ _ b h)

theorem square_strict (a b : M.Num) (h : strict M a b) : strict M (M.mul a a) (M.mul b b) := by
  have hb := le_strict_trans F HV s _ _ _ (F.B9 a) h
  apply le_strict_trans F HV s _ (M.mul b a) _
  · exact mul_mono F HV s _ _ _ h.1
  · rw [mul_comm F HV s b a]
    exact mul_strict F HV s a b b h hb

theorem sqrt_unique (x a b : M.Num) (ha : SqrtM M x a) (hb : SqrtM M x b) : a=b := by
  by_cases he:a=b
  · exact he
  · rcases F.B10 a b with h|h
    · have hs := square_mono F HV s (suc M a) b (suc_le_of_strict F _ _ ⟨h,he⟩)
      have hh := le_trans F HV s _ _ _ hs hb.1
      exact False.elim (ha.2.2 (F.B7 _ _ ha.2.1 hh))
    · have hs := square_mono F HV s (suc M b) a (suc_le_of_strict F _ _ ⟨h,Ne.symm he⟩)
      have hh := le_trans F HV s _ _ _ hs ha.1
      exact False.elim (hb.2.2 (F.B7 _ _ hb.2.1 hh))

theorem sqrt_square (a : M.Num) : SqrtM M (M.mul a a) a := by
  exact ⟨le_refl F _,square_strict F HV s _ _ ((F.B11 _ _).mp (le_refl F _))⟩

theorem pow4_sqrt (x : M.Num) (H : Pow4M M x) :
    ∃ a,M.le a x ∧ Pow2M M a ∧ SqrtM M x a ∧ x=M.mul a a := by
  obtain ⟨a,ha,hp,rfl⟩ := (pow4_square_iff F HV s x).mp H
  exact ⟨a,ha,hp,sqrt_square F HV s a,rfl⟩

theorem pow2_sq_pow4 (a : M.Num) (H : Pow2M M a) : Pow4M M (M.mul a a) :=
  ⟨pow2_mul F HV s a a H H,pow2_square_rem3 F HV s a H⟩

theorem lenBit_lt_double (u x : M.Num) (H : LenBitM M u x) : M.le u x := by
  rcases H with ⟨_,he,_⟩|⟨q,_,r,_,hq,hr⟩
  · exact False.elim ((one_positive F HV s).2 he)
  · obtain ⟨a,_,ha,ha'⟩ := hr
    have h1q : M.le M.one q := by
      rw [ha,add_comm F HV s]
      exact F.B8 _ _
    have hh := mul_mono_left F HV s M.one q u h1q
    rw [mul_one F HV s] at hh
    rw [hq.1]
    exact le_trans F HV s _ _ _ hh (F.B8 _ _)

theorem lenBit_iff_odd_quotient (u x : M.Num) (hu : strict M M.zero u) :
    LenBitM M u x ↔ ∃ q r,QRM M x u q r ∧ RemM M q (nv M 2) M.one := by
  constructor
  · rintro (⟨he,_,_⟩|⟨q,_,r,_,hq,hr⟩)
    · exact False.elim (hu.2 he.symm)
    · exact ⟨q,r,hq,hr⟩
  · rintro ⟨q,r,hq,hr⟩
    have hq' := (rem_build F HV s _ _ _ _ hq)
    obtain ⟨a,ha,hA⟩ := hq'
    have hEq := (qr_unique F HV s x u q r a r hq hA).1
    exact Or.inr ⟨q,hEq.symm ▸ ha,r,hq.2.1,hq,hr⟩

theorem lenBit_add_double (u x k : M.Num) (hu : strict M M.zero u) :
    LenBitM M u (M.add x (M.mul (M.mul (nv M 2) u) k)) ↔ LenBitM M u x := by
  obtain ⟨q,_,r,_,hq⟩ := divmod_total F HV s x u hu
  have hQR : QRM M (M.add x (M.mul (M.mul (nv M 2) u) k)) u
      (M.add q (M.mul (nv M 2) k)) r := by
    refine ⟨?_,hq.2⟩
    rw [hq.1,mul_add F HV s,← mul_assoc F HV s u (nv M 2) k,mul_comm F HV s u (nv M 2)]
    rw [add_assoc F HV s (M.mul u q),add_comm F HV s r,← add_assoc F HV s]
  rw [lenBit_iff_odd_quotient F HV s _ _ hu,lenBit_iff_odd_quotient F HV s _ _ hu]
  have he (z p r' : M.Num) (H : QRM M z u p r') :
      (∃ q r,QRM M z u q r ∧ RemM M q (nv M 2) M.one) ↔ RemM M p (nv M 2) M.one := by
    constructor
    · rintro ⟨a,b,ha,hb⟩
      have he := (qr_unique F HV s z u a b p r' ha H).1
      exact he ▸ hb
    · intro h; exact ⟨p,r',H,h⟩
  rw [he _ _ _ hQR,he _ _ _ hq]
  exact rem_add_multiple_iff F HV s _ _ _ _ (two_positive F)

theorem lenBit_add_power (u v x : M.Num) (hu : Pow2M M u) (hv : Pow2M M v)
    (h : strict M u v) (k : M.Num) :
    LenBitM M u (M.add x (M.mul v k)) ↔ LenBitM M u x := by
  have hD := pow2_divides F HV s (M.mul (nv M 2) u) v
    ((pow2_double_iff F HV s u).mp hu) hv (pow2_gap F HV s u v hu hv h)
  obtain ⟨q,_,he⟩ := hD
  rw [← he,mul_assoc F HV s]
  exact lenBit_add_double F HV s u x (M.mul q k) hu.1

theorem lenBit_add_doubled_power (u v x k : M.Num) (hu : Pow2M M u) (hv : Pow2M M v)
    (h : M.le u v) :
    LenBitM M u (M.add x (M.mul (M.mul (nv M 2) v) k)) ↔ LenBitM M u x := by
  obtain ⟨q,_,he⟩ := pow2_divides F HV s u v hu hv h
  rw [← he,← mul_assoc F HV s (nv M 2) u q,mul_assoc F HV s (M.mul (nv M 2) u) q k]
  exact lenBit_add_double F HV s _ _ _ hu.1

theorem lenBit_at_new (u x : M.Num) (hu : strict M M.zero u) (hx : strict M x u) :
    LenBitM M u (M.add x u) := by
  apply (lenBit_iff_odd_quotient F HV s _ _ hu).mpr
  refine ⟨M.one,x,⟨?_,hx⟩,?_⟩
  · rw [mul_one F HV s,add_comm F HV s]
  · rw [← nv_one F HV s]
    exact rem_numeral F HV s 1 2 0 1 (by decide) (by decide)

theorem root_proper (t a : M.Num) (ht : strict M (nv M 2) t) (hp : Pow2M M a)
    (he : t=M.mul a a) : strict M a t := by
  have h1 := one_le_positive F HV s a hp.1
  have hstrict : strict M M.one a := by
    refine ⟨h1,?_⟩
    intro ha
    rw [← ha,one_mul F HV s] at he
    have h21 : strict M M.one (nv M 2) := by rw [← nv_one F HV s]; exact nv_strict F 1 2 (by decide)
    rw [he] at ht
    exact h21.2 (F.B7 _ _ h21.1 ht.1)
  rw [he]
  have h := mul_strict F HV s M.one a a hstrict hp.1
  rw [one_mul F HV s] at h
  exact h

theorem mask_at_pow4 (m t : M.Num) (H : MaskM M m) (ht : M.le t m)
    (hp : Pow2M M t) (h2 : strict M (nv M 2) t) :
    LenBitM M t m ↔ ∃ a,Pow2M M a ∧ t=M.mul a a ∧ LenBitM M a m := by
  constructor
  · intro Hbit
    obtain ⟨h4,u,hu,hs,hb⟩ := (H.2.2 t ht ⟨hp,h2⟩).mp Hbit
    obtain ⟨a,ha,hpa,hsa,he⟩ := pow4_sqrt F HV s t h4
    have h := sqrt_unique F HV s t a u hsa hs
    subst u
    exact ⟨a,hpa,he,hb⟩
  · rintro ⟨a,ha,he,hb⟩
    have hroot := root_proper F HV s t a h2 ha he
    have h4 : Pow4M M t := he.symm ▸ pow2_sq_pow4 F HV s a ha
    exact (H.2.2 t ht ⟨hp,h2⟩).mpr ⟨h4,a,hroot.1,he.symm ▸ sqrt_square F HV s a,hb⟩

theorem mask_compare (m n t : M.Num) (HM : MaskM M m) (HN : MaskM M n)
    (htm : M.le t m) (htn : M.le t n) (hp : Pow2M M t) :
    LenBitM M t m ↔ LenBitM M t n := by
  let p := (imp (and (pow2 (free 0)) (and (le (free 0) (free 1)) (le (free 0) (free 2))))
    (iff (lenBit (free 0) (free 1)) (lenBit (free 0) (free 2)))) 0
  let ns := pairEnv m n
  have he (t : M.Num) : Eval M (push t ns) s p ↔
    Pow2M M t→M.le t m→M.le t n→(LenBitM M t m ↔ LenBitM M t n) := by
    simp [p,ns,pairEnv,pow2,Pow2M,divides,DvdM,lenBit,LenBitM,qr,QRM,rem,RemM,
      all,existsN,free,eq,le,lt,imp,iff,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,mul,zero,one,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict,and_imp,
      iff_iff_implies_and_implies]
  have hh := strong_induction F HV s p ns t (by
    intro u IH
    apply (he u).mpr
    intro hpu hum hun
    by_cases h1:u=M.one
    · subst u; exact ⟨fun h=>False.elim (HM.1 h),fun h=>False.elim (HN.1 h)⟩
    by_cases h2:u=nv M 2
    · subst u; exact ⟨fun _=>HN.2.1,fun _=>HM.2.1⟩
    have h2' : strict M (nv M 2) u := by
      have h1' := one_le_positive F HV s u hpu.1
      have h1s : strict M M.one u := ⟨h1',Ne.symm h1⟩
      have h2le := suc_le_of_strict F _ _ h1s
      rw [← nv_two F HV s] at h2le
      exact ⟨h2le,Ne.symm h2⟩
    rw [mask_at_pow4 F HV s m u HM hum hpu h2',mask_at_pow4 F HV s n u HN hun hpu h2']
    constructor
    · rintro ⟨a,ha,heq,hb⟩
      have hroot := root_proper F HV s u a h2' ha heq
      exact ⟨a,ha,heq,((he a).mp (IH a hroot) ha
        (le_trans F HV s _ _ _ hroot.1 hum) (le_trans F HV s _ _ _ hroot.1 hun)).mp hb⟩
    · rintro ⟨a,ha,heq,hb⟩
      have hroot := root_proper F HV s u a h2' ha heq
      exact ⟨a,ha,heq,((he a).mp (IH a hroot) ha
        (le_trans F HV s _ _ _ hroot.1 hum) (le_trans F HV s _ _ _ hroot.1 hun)).mpr hb⟩)
  exact (he t).mp hh hp htm htn

theorem mask_spacing (m p q : M.Num) (H : MaskM M m) (hp : Pow2M M p) (hq : Pow2M M q)
    (hbp : LenBitM M p m) (hbq : LenBitM M q m) (h : strict M p q) :
    M.le (M.mul p p) q := by
  let P := (imp (and (pow2 (free 0)) (lenBit (free 0) (free 1)))
    (all (free 0) fun p=>imp
      (and (pow2 p) (and (lenBit p (free 1)) (lt p (free 0)))) (le (sq p) (free 0)))) 0
  let ns : NEnv M := fun _=>m
  have he (q : M.Num) : Eval M (push q ns) s P ↔
    Pow2M M q→LenBitM M q m→∀ p,M.le p q→Pow2M M p→LenBitM M p m→strict M p q→M.le (M.mul p p) q := by
    simp [P,ns,pow2,Pow2M,divides,DvdM,lenBit,LenBitM,qr,QRM,rem,RemM,sq,
      all,existsN,free,eq,le,lt,imp,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,mul,zero,one,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict,and_imp]
  have hh := strong_induction F HV s P ns q (by
    intro t IH
    apply (he t).mpr
    intro hpt hbt u hut hpu hbu hs
    have hu1 : strict M M.one u := by
      refine ⟨one_le_positive F HV s _ hpu.1,?_⟩
      intro he
      rw [← he] at hbu
      exact H.1 hbu
    have hu2 := suc_le_of_strict F _ _ hu1
    rw [← nv_two F HV s] at hu2
    by_cases h2:u=nv M 2
    · subst u; exact pow2_gap F HV s _ _ hpu hpt hs
    · have hu2' : strict M (nv M 2) u := ⟨hu2,Ne.symm h2⟩
      have ht2 := strict_le_trans F HV s _ _ _ hu2' hs.1
      obtain ⟨a,hpa,ha,hba⟩ := (mask_at_pow4 F HV s m u H (lenBit_lt_double F HV s _ _ hbu) hpu hu2').mp hbu
      obtain ⟨b,hpb,hb,hbb⟩ := (mask_at_pow4 F HV s m t H (lenBit_lt_double F HV s _ _ hbt) hpt ht2).mp hbt
      have hab : strict M a b := by
        by_cases heq:a=b
        · subst b; exact False.elim (hs.2 (ha.trans hb.symm))
        · rcases F.B10 a b with h|h
          · exact ⟨h,heq⟩
          · have hh := square_mono F HV s b a h
            rw [← ha,← hb] at hh
            exact False.elim (hs.2 (F.B7 _ _ hs.1 hh))
      have hproper := root_proper F HV s t b ht2 hpb hb
      have hle := (he b).mp (IH b hproper) hpb hbb a hab.1 hpa hba hab
      rw [← ha] at hle
      rw [hb]
      exact square_mono F HV s _ _ hle)
  exact (he q).mp hh hq hbq p h.1 hp hbp h

theorem ppow2_gap (p q : M.Num) (hp : PPow2M M p) (hq : PPow2M M q) (h : strict M p q) :
    M.le (M.mul p p) q := by
  obtain ⟨hm,a,ha,ha',HA,hA⟩ := hp
  obtain ⟨hn,b,hb,hb',HB,hB⟩ := hq
  have hpa := lenBit_lt_double F HV s p a hA
  have hqb := lenBit_lt_double F HV s q b hB
  have hpb := le_trans F HV s _ _ _ h.1 hqb
  have hbit := (mask_compare F HV s a b p HA HB hpa hpb hm).mp hA
  exact mask_spacing F HV s b p q HB hm hn hbit hB h

end ATGPaperIIICNBareMask
#print axioms ATGPaperIIICNBareMask.rem_build
#print axioms ATGPaperIIICNBareMask.rem_add_multiple
#print axioms ATGPaperIIICNBareMask.rem_add_multiple_iff
#print axioms ATGPaperIIICNBareMask.rem_product_reduce
#print axioms ATGPaperIIICNBareMask.rem_square_reduce
#print axioms ATGPaperIIICNBareMask.rem_numeral
#print axioms ATGPaperIIICNBareMask.three_not_even
#print axioms ATGPaperIIICNBareMask.pow2_rem3
#print axioms ATGPaperIIICNBareMask.pow2_square_rem3
#print axioms ATGPaperIIICNBareMask.pow2_double_square_rem3
#print axioms ATGPaperIIICNBareMask.pow4_square_iff
#print axioms ATGPaperIIICNBareMask.square_mono
#print axioms ATGPaperIIICNBareMask.square_strict
#print axioms ATGPaperIIICNBareMask.sqrt_unique
#print axioms ATGPaperIIICNBareMask.sqrt_square
#print axioms ATGPaperIIICNBareMask.pow4_sqrt
#print axioms ATGPaperIIICNBareMask.pow2_sq_pow4
#print axioms ATGPaperIIICNBareMask.lenBit_lt_double
#print axioms ATGPaperIIICNBareMask.lenBit_iff_odd_quotient
#print axioms ATGPaperIIICNBareMask.lenBit_add_double
#print axioms ATGPaperIIICNBareMask.lenBit_add_power
#print axioms ATGPaperIIICNBareMask.lenBit_add_doubled_power
#print axioms ATGPaperIIICNBareMask.lenBit_at_new
#print axioms ATGPaperIIICNBareMask.root_proper
#print axioms ATGPaperIIICNBareMask.mask_at_pow4
#print axioms ATGPaperIIICNBareMask.mask_compare
#print axioms ATGPaperIIICNBareMask.mask_spacing
#print axioms ATGPaperIIICNBareMask.ppow2_gap
