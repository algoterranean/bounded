import PaperIIICNBare

namespace ATGPaperIIICNBarePow
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem nv_one : nv M 1=M.one := zero_add F HV s _
theorem nv_two : nv M 2=suc M M.one := by rw [nv_suc,nv_one F HV s]
theorem one_positive : strict M M.zero M.one := by rw [← nv_one F HV s]; exact nv_strict F 0 1 (by decide)
omit HV s in
theorem two_positive : strict M M.zero (nv M 2) := nv_strict F 0 2 (by decide)

theorem one_le_positive (x : M.Num) (hx : strict M M.zero x) : M.le M.one x := by
  have h := suc_le_of_strict F _ _ hx
  unfold suc at h
  rw [zero_add F HV s] at h
  exact h

theorem mul_one (a : M.Num) : M.mul a M.one=a := by
  rw [mul_comm F HV s,one_mul F HV s]

theorem two_mul (a : M.Num) : M.mul (nv M 2) a=M.add a a := by
  rw [mul_comm F HV s,nv_two F HV s,F.B6,mul_one F HV s]

theorem mul_le_of_pos_left (a b : M.Num) (ha : strict M M.zero a) :
    M.le b (M.mul a b) := by
  have h := mul_mono F HV s M.one a b (one_le_positive F HV s _ ha)
  rw [one_mul F HV s] at h
  exact h

theorem mul_cancel_pos (a b c : M.Num) (hc : strict M M.zero c)
    (he : M.mul a c=M.mul b c) : a=b := by
  rcases F.B10 a b with h|h
  · by_cases heq:a=b
    · exact heq
    · exact False.elim ((mul_strict F HV s a b c ⟨h,heq⟩ hc).2 he)
  · by_cases heq:a=b
    · exact heq
    · exact False.elim ((mul_strict F HV s b a c ⟨h,Ne.symm heq⟩ hc).2 he.symm)

theorem mul_le_cancel_pos (a b c : M.Num) (hc : strict M M.zero c)
    (he : M.le (M.mul a c) (M.mul b c)) : M.le a b := by
  rcases F.B10 a b with h|h
  · exact h
  · by_cases heq:a=b
    · subst b; exact le_refl F _
    · have hh := mul_strict F HV s b a c ⟨h,Ne.symm heq⟩ hc
      exact False.elim (hh.2 (F.B7 _ _ hh.1 he))

theorem dvd_iff (a b : M.Num) (ha : strict M M.zero a) :
    DvdM M a b ↔ ∃ q,M.mul a q=b := by
  constructor
  · rintro ⟨q,_,h⟩; exact ⟨q,h⟩
  · rintro ⟨q,rfl⟩
    exact ⟨q,mul_le_of_pos_left F HV s a q ha,rfl⟩

theorem dvd_self (a : M.Num) (ha : strict M M.zero a) : DvdM M a a :=
  (dvd_iff F HV s a a ha).mpr ⟨M.one,mul_one F HV s a⟩

theorem one_dvd (a : M.Num) : DvdM M M.one a := ⟨a,le_refl F _,one_mul F HV s a⟩

theorem dvd_trans (a b c : M.Num) (ha : strict M M.zero a)
    (h : DvdM M a b) (k : DvdM M b c) : DvdM M a c := by
  obtain ⟨u,_,hu⟩ := h
  obtain ⟨v,_,hv⟩ := k
  exact (dvd_iff F HV s a c ha).mpr ⟨M.mul u v,by rw [← mul_assoc F HV s,hu,hv]⟩

theorem dvd_double (a b : M.Num) (ha : strict M M.zero a) (h : DvdM M a b) :
    DvdM M a (M.mul (nv M 2) b) := by
  obtain ⟨u,_,hu⟩ := h
  apply (dvd_iff F HV s a _ ha).mpr
  refine ⟨M.mul (nv M 2) u,?_⟩
  rw [← mul_assoc F HV s,mul_comm F HV s a (nv M 2),mul_assoc F HV s,hu]

theorem two_divides_or_odd (a : M.Num) :
    DvdM M (nv M 2) a ∨ ∃ q,a=M.add (M.mul (nv M 2) q) M.one := by
  obtain ⟨q,hq,r,hr,he,hrs⟩ := divmod_total F HV s a (nv M 2) (two_positive F)
  obtain ⟨k,hk,he'⟩ := numeral_strict_exhaust F r 2 hrs
  have h : k=0 ∨ k=1 := by omega
  rcases h with rfl|rfl
  · left
    refine ⟨q,hq,?_⟩
    change r=M.zero at he'
    rw [he',F.B3] at he
    exact he.symm
  · right
    refine ⟨q,?_⟩
    rw [he',nv_one F HV s] at he
    exact he

theorem odd_not_even (a q : M.Num) (h : a=M.add (M.mul (nv M 2) q) M.one) :
    ¬DvdM M (nv M 2) a := by
  rintro ⟨t,_,ht⟩
  have h1 : QRM M a (nv M 2) q M.one := ⟨h,by rw [← nv_one F HV s]; exact nv_strict F 1 2 (by decide)⟩
  have h2 : QRM M a (nv M 2) t M.zero := ⟨by rw [F.B3,ht],two_positive F⟩
  exact (one_positive F HV s).2 ((qr_unique F HV s a (nv M 2) q M.one t M.zero h1 h2).2.symm)

theorem odd_product_equation (a b : M.Num) :
  M.mul (M.add (M.mul (nv M 2) a) M.one) (M.add (M.mul (nv M 2) b) M.one)=
    M.add (M.mul (nv M 2) (M.add (M.add (M.mul (M.mul (nv M 2) a) b) a) b)) M.one := by
  rw [add_mul F HV s,mul_add F HV s,mul_one F HV s,one_mul F HV s,
    mul_add F HV s,mul_add F HV s,add_assoc F HV s]
  have he : M.mul (M.mul (nv M 2) a) (M.mul (nv M 2) b)=
    M.mul (nv M 2) (M.mul (M.mul (nv M 2) a) b) := by
    rw [← mul_assoc F HV s,mul_comm F HV s (M.mul (nv M 2) a) (nv M 2),mul_assoc F HV s]
  rw [he]
  repeat rw [← add_assoc F HV s]

theorem even_product (a b : M.Num) (h : DvdM M (nv M 2) (M.mul a b)) :
    DvdM M (nv M 2) a ∨ DvdM M (nv M 2) b := by
  rcases two_divides_or_odd F HV s a with ha|⟨u,hu⟩
  · exact Or.inl ha
  rcases two_divides_or_odd F HV s b with hb|⟨v,hv⟩
  · exact Or.inr hb
  have hodd : M.mul a b=M.add (M.mul (nv M 2) (M.add (M.add (M.mul (M.mul (nv M 2) u) v) u) v)) M.one := by
    rw [hu,hv,odd_product_equation F HV s]
  exact False.elim ((odd_not_even F HV s _ _ hodd) h)

theorem pow2_double_iff (x : M.Num) : Pow2M M x ↔ Pow2M M (M.mul (nv M 2) x) := by
  constructor
  · rintro ⟨hx,H⟩
    refine ⟨mul_pos F HV s _ _ (two_positive F) hx,?_⟩
    intro y hy ⟨hy1,hyD⟩
    have hyp := le_strict_trans F HV s _ _ _ (F.B9 _) hy1
    by_cases h : DvdM M (nv M 2) y
    · exact h
    · obtain ⟨q,hq,he⟩ := hyD
      have hEven : DvdM M (nv M 2) (M.mul y q) := (dvd_iff F HV s _ _ (two_positive F)).mpr ⟨x,he.symm⟩
      obtain ⟨z,_,hz⟩ := (even_product F HV s y q hEven).resolve_left h
      have hEq : M.mul (M.mul y z) (nv M 2)=M.mul x (nv M 2) := by
        rw [mul_assoc F HV s,mul_comm F HV s z (nv M 2),hz,he,mul_comm F HV s x (nv M 2)]
      have hx' := mul_cancel_pos F HV s _ _ (nv M 2) (two_positive F) hEq
      have hd := (dvd_iff F HV s y x hyp).mpr ⟨z,hx'⟩
      have hzpos : strict M M.zero z := by
        refine ⟨F.B9 _,?_⟩
        intro hz0
        rw [← hz0,F.B5] at hx'
        exact hx.2 hx'
      have hyx := mul_mono_left F HV s M.one z y (one_le_positive F HV s _ hzpos)
      rw [mul_one F HV s,hx'] at hyx
      exact H y hyx ⟨hy1,hd⟩
  · rintro ⟨hx,H⟩
    have hx' : strict M M.zero x := by
      refine ⟨F.B9 _,?_⟩
      intro h
      rw [← h,F.B5] at hx
      exact hx.2 rfl
    refine ⟨hx',?_⟩
    intro y hy ⟨hy1,hd⟩
    have hy' := le_strict_trans F HV s _ _ _ (F.B9 _) hy1
    exact H y (le_trans F HV s _ _ _ hy (mul_le_of_pos_left F HV s _ _ (two_positive F)))
      ⟨hy1,dvd_double F HV s y x hy' hd⟩

theorem pow2_half (x : M.Num) (H : Pow2M M x) (hx : strict M M.one x) :
    ∃ q,Pow2M M q ∧ x=M.mul (nv M 2) q ∧ strict M q x := by
  obtain ⟨q,_,he⟩ := H.2 x (le_refl F _) ⟨hx,dvd_self F HV s x H.1⟩
  have hq := (pow2_double_iff F HV s q).mpr (he.symm ▸ H)
  refine ⟨q,hq,he.symm,?_⟩
  rw [← he,two_mul F HV s]
  have hh := add_strict_left F HV s M.zero q q hq.1
  rw [F.B3] at hh
  exact hh

theorem strong_induction (p : Formula) (n : NEnv M) (a : M.Num)
    (hs : ∀ t,(∀ z,strict M z t→Eval M (push z n) s p)→Eval M (push t n) s p) :
    Eval M (push a n) s p := by
  let q := Formula.allLE (.var 0) (subBound (fun i=>.var (if i=0 then 0 else i+1)) id p)
  have he (t : M.Num) : Eval M (push t n) s q ↔
      ∀ z,M.le z t→Eval M (push z n) s p := by
    change (∀ z,M.le z t→Eval M (push z (push t n)) s (subBound
      (fun i=>.var (if i=0 then 0 else i+1)) id p)) ↔ _
    have he' (z : M.Num) : subNEnv M (push z (push t n)) s
        (fun i=>.var (if i=0 then 0 else i+1))=push z n := by
      funext i; cases i <;> rfl
    constructor
    · intro H z hz
      have hh := H z hz
      rwa [eval_subBound,he'] at hh
    · intro H z hz
      rw [eval_subBound,he']
      exact H z hz
  have hh := induction_at F HV q n s
    (by apply (he M.zero).mpr
        intro z hz
        have hz0 := F.B7 _ _ hz (F.B9 _)
        subst z
        exact hs M.zero (fun z hz=>False.elim (hz.2 (F.B7 _ _ hz.1 (F.B9 _)))))
    (by intro t IH
        apply (he (suc M t)).mpr
        intro z hz
        rcases (le_suc_split F _ _).mp hz with h|rfl
        · exact (he t).mp IH z h
        · exact hs _ (fun z hz=>(he t).mp IH z ((F.B11 _ _).mpr hz))) a
  exact (he a).mp hh a (le_refl F _)

omit F HV s in
theorem pow2_eval (M : Model) (x : M.Num) (s : SEnv M) :
    Eval M (fun _=>x) s (pow2 (free 0) 0) ↔ Pow2M M x := by
  simp [pow2,Pow2M,divides,DvdM,all,existsN,free,eq,lt,imp,
    PaperI.NativeFormula.and,zero,one,mul,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict]

theorem pow2_one : Pow2M M M.one := by
  refine ⟨one_positive F HV s,?_⟩
  intro y hy ⟨hy1,_⟩
  exact False.elim (hy1.2 (F.B7 _ _ hy1.1 hy))

theorem pow2_divides (a b : M.Num) (ha : Pow2M M a) (hb : Pow2M M b) (hab : M.le a b) :
    DvdM M a b := by
  let p := (all (free 0) fun a=>imp (and (pow2 a) (pow2 (free 0))) (divides a (free 0))) 0
  let n : NEnv M := fun _=>M.zero
  have he (b : M.Num) : Eval M (push b n) s p ↔
      ∀ a,M.le a b→Pow2M M a→Pow2M M b→DvdM M a b := by
    simp [p,n,pow2,Pow2M,divides,DvdM,all,existsN,free,eq,lt,imp,
      PaperI.NativeFormula.and,zero,one,mul,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict,and_imp]
  have hh := strong_induction F HV s p n b (by
    intro t IH
    apply (he t).mpr
    intro r hrt hr ht
    have hr1 := one_le_positive F HV s r hr.1
    have ht1 := one_le_positive F HV s t ht.1
    by_cases h0 : r=M.one
    · subst r; exact one_dvd F HV s _
    · have h1 : strict M M.one r := ⟨hr1,Ne.symm h0⟩
      have ht1' : strict M M.one t := strict_le_trans F HV s _ _ _ h1 hrt
      obtain ⟨u,hu,hru,hur⟩ := pow2_half F HV s r hr h1
      obtain ⟨v,hv,htv,hvt⟩ := pow2_half F HV s t ht ht1'
      have huv : M.le u v := by
        rw [hru,htv,mul_comm F HV s (nv M 2) u,mul_comm F HV s (nv M 2) v] at hrt
        exact mul_le_cancel_pos F HV s u v (nv M 2) (two_positive F) hrt
      obtain ⟨w,_,hw⟩ := (he v).mp (IH v hvt) u huv hu hv
      exact (dvd_iff F HV s r t hr.1).mpr ⟨w,by rw [hru,htv,mul_assoc F HV s,hw]⟩)
  exact (he b).mp hh a hab ha hb

theorem pow2_gap (a b : M.Num) (ha : Pow2M M a) (hb : Pow2M M b) (h : strict M a b) :
    M.le (M.mul (nv M 2) a) b := by
  obtain ⟨q,_,he⟩ := pow2_divides F HV s a b ha hb h.1
  have hq : strict M M.zero q := by
    refine ⟨F.B9 _,?_⟩
    intro hq
    rw [← hq,F.B5] at he
    exact hb.1.2 he
  have h1 : strict M M.one q := by
    refine ⟨one_le_positive F HV s q hq,?_⟩
    intro hq
    rw [← hq,mul_one F HV s] at he
    exact h.2 he
  have h2 := suc_le_of_strict F _ _ h1
  rw [← nv_two F HV s] at h2
  rw [← he,mul_comm F HV s (nv M 2) a]
  exact mul_mono_left F HV s _ _ _ h2

theorem pow2_quotient (a b q : M.Num) (ha : Pow2M M a) (hb : Pow2M M b)
    (he : M.mul a q=b) : Pow2M M q := by
  have hq : strict M M.zero q := by
    refine ⟨F.B9 _,?_⟩
    intro hz; rw [← hz,F.B5] at he; exact hb.1.2 he
  refine ⟨hq,?_⟩
  intro y hy ⟨hy1,hd⟩
  have hyp := le_strict_trans F HV s _ _ _ (F.B9 _) hy1
  have hqb : M.le q b := he ▸ mul_le_of_pos_left F HV s a q ha.1
  have hdb : DvdM M q b := (dvd_iff F HV s q b hq).mpr ⟨a,by rw [mul_comm F HV s,he]⟩
  exact hb.2 y (le_trans F HV s _ _ _ hy hqb) ⟨hy1,dvd_trans F HV s y q b hyp hd hdb⟩

theorem pow2_mul (a b : M.Num) (ha : Pow2M M a) (hb : Pow2M M b) : Pow2M M (M.mul a b) := by
  let p := (imp (pow2 (free 0)) (pow2 (mul (free 1) (free 0)))) 0
  let n : NEnv M := fun _=>a
  have he (b : M.Num) : Eval M (push b n) s p ↔ (Pow2M M b→Pow2M M (M.mul a b)) := by
    simp [p,n,pow2,Pow2M,divides,DvdM,all,existsN,free,eq,lt,imp,mul,
      PaperI.NativeFormula.and,zero,one,mul,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict]
  have hh := strong_induction F HV s p n b (by
    intro t IH
    apply (he t).mpr
    intro ht
    by_cases h0:t=M.one
    · subst t; rw [mul_one F HV s]; exact ha
    · obtain ⟨q,hq,hEq,hqt⟩ := pow2_half F HV s t ht ⟨one_le_positive F HV s t ht.1,Ne.symm h0⟩
      have hp := (he q).mp (IH q hqt) hq
      have hdouble := (pow2_double_iff F HV s _).mp hp
      rw [hEq,← mul_assoc F HV s,mul_comm F HV s a (nv M 2),mul_assoc F HV s]
      exact hdouble)
  exact (he b).mp hh hb

theorem pow2_square_or_double_square (b : M.Num) (hb : Pow2M M b) :
    ∃ a,M.le a b ∧ Pow2M M a ∧
      (b=M.mul a a ∨ b=M.mul (nv M 2) (M.mul a a)) := by
  let p := (imp (pow2 (free 0)) (existsN (free 0) fun a=>and (pow2 a)
    (or (eq (free 0) (sq a)) (eq (free 0) (mul (numeral 2) (sq a)))))) 0
  let n : NEnv M := fun _=>M.zero
  have he (b : M.Num) : Eval M (push b n) s p ↔
      (Pow2M M b→∃ a,M.le a b ∧ Pow2M M a ∧ (b=M.mul a a ∨ b=M.mul (nv M 2) (M.mul a a))) := by
    simp [p,n,pow2,Pow2M,divides,DvdM,all,existsN,free,eq,lt,imp,mul,sq,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,zero,one,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict]
  have hh := strong_induction F HV s p n b (by
    intro t IH
    apply (he t).mpr
    intro ht
    by_cases h0:t=M.one
    · subst t; exact ⟨M.one,le_refl F _,pow2_one F HV s,Or.inl (by rw [one_mul F HV s])⟩
    · obtain ⟨q,hq,hEq,hqt⟩ := pow2_half F HV s t ht ⟨one_le_positive F HV s t ht.1,Ne.symm h0⟩
      obtain ⟨a,ha,hpa,haEq|haEq⟩ := (he q).mp (IH q hqt) hq
      · exact ⟨a,le_trans F HV s _ _ _ ha hqt.1,hpa,Or.inr (by rw [hEq,haEq])⟩
      · refine ⟨M.mul (nv M 2) a,?_,(pow2_double_iff F HV s _).mp hpa,Or.inl ?_⟩
        · rw [hEq]; exact mul_mono_left F HV s _ _ _ ha
        · rw [hEq,haEq,← mul_assoc F HV s (nv M 2) (nv M 2) (M.mul a a)]
          rw [mul_assoc F HV s (nv M 2) (nv M 2),← mul_assoc F HV s (nv M 2) a a]
          -- rearrange the middle fixed factor
          rw [← mul_assoc F HV s (M.mul (nv M 2) a) (nv M 2) a]
          rw [mul_assoc F HV s (nv M 2) a (nv M 2),mul_comm F HV s a (nv M 2),← mul_assoc F HV s (nv M 2) (nv M 2) a]
          repeat rw [mul_assoc F HV s])
  exact (he b).mp hh hb

end ATGPaperIIICNBarePow
#print axioms ATGPaperIIICNBarePow.nv_one
#print axioms ATGPaperIIICNBarePow.nv_two
#print axioms ATGPaperIIICNBarePow.one_positive
#print axioms ATGPaperIIICNBarePow.two_positive
#print axioms ATGPaperIIICNBarePow.one_le_positive
#print axioms ATGPaperIIICNBarePow.mul_one
#print axioms ATGPaperIIICNBarePow.two_mul
#print axioms ATGPaperIIICNBarePow.mul_le_of_pos_left
#print axioms ATGPaperIIICNBarePow.mul_cancel_pos
#print axioms ATGPaperIIICNBarePow.mul_le_cancel_pos
#print axioms ATGPaperIIICNBarePow.dvd_iff
#print axioms ATGPaperIIICNBarePow.dvd_self
#print axioms ATGPaperIIICNBarePow.one_dvd
#print axioms ATGPaperIIICNBarePow.dvd_trans
#print axioms ATGPaperIIICNBarePow.dvd_double
#print axioms ATGPaperIIICNBarePow.two_divides_or_odd
#print axioms ATGPaperIIICNBarePow.odd_not_even
#print axioms ATGPaperIIICNBarePow.odd_product_equation
#print axioms ATGPaperIIICNBarePow.even_product
#print axioms ATGPaperIIICNBarePow.pow2_double_iff
#print axioms ATGPaperIIICNBarePow.pow2_half
#print axioms ATGPaperIIICNBarePow.strong_induction
#print axioms ATGPaperIIICNBarePow.pow2_eval
#print axioms ATGPaperIIICNBarePow.pow2_one
#print axioms ATGPaperIIICNBarePow.pow2_divides
#print axioms ATGPaperIIICNBarePow.pow2_gap
#print axioms ATGPaperIIICNBarePow.pow2_quotient
#print axioms ATGPaperIIICNBarePow.pow2_mul
#print axioms ATGPaperIIICNBarePow.pow2_square_or_double_square
