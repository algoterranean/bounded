import PaperIIICNBareRecords

namespace ATGPaperIIICNBareInverse
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBarePPow ATGPaperIIICNBareRecords

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem square_inj (a b : M.Num) (h : M.mul a a=M.mul b b) : a=b := by
  exact F.B7 _ _ (sq_le_cancel F HV s _ _ (h ▸ le_refl F _))
    (sq_le_cancel F HV s _ _ (h.symm ▸ le_refl F _))

theorem same_value_branch (a b r r' y : M.Num) (ha : Pow2M M a) (hb : Pow2M M b)
    (H : (r=M.zero ∧ y=M.mul a a) ∨
      (r=M.one ∧ y=M.add (M.mul a a) (M.mul a a)))
    (K : (r'=M.zero ∧ y=M.mul b b) ∨
      (r'=M.one ∧ y=M.add (M.mul b b) (M.mul b b))) :
    a=b ∧ r=r' := by
  rcases H with ⟨hr,hy⟩|⟨hr,hy⟩ <;> rcases K with ⟨hr',hy'⟩|⟨hr',hy'⟩
  · exact ⟨square_inj F HV s a b (hy.symm.trans hy'),hr.trans hr'.symm⟩
  · have h1 := pow2_square_rem3 F HV s a ha
    have h2 := pow2_double_square_rem3 F HV s b hb
    rw [two_mul F HV s,← hy'] at h2
    rw [← hy] at h1
    have he := rem_unique F HV s y (nv M 3) M.one (nv M 2) h1 h2
    rw [← nv_one F HV s] at he
    exact False.elim (nv_ne F 1 2 (by decide) he)
  · have h1 := pow2_square_rem3 F HV s b hb
    have h2 := pow2_double_square_rem3 F HV s a ha
    rw [two_mul F HV s,← hy] at h2
    rw [← hy'] at h1
    have he := rem_unique F HV s y (nv M 3) M.one (nv M 2) h1 h2
    rw [← nv_one F HV s] at he
    exact False.elim (nv_ne F 1 2 (by decide) he)
  · have he := hy.symm.trans hy'
    rw [← two_mul F HV s,← two_mul F HV s,
      mul_comm F HV s (nv M 2) (M.mul a a),mul_comm F HV s (nv M 2) (M.mul b b)] at he
    exact ⟨square_inj F HV s a b (mul_cancel_pos F HV s _ _ _ (two_positive F) he),hr.trans hr'.symm⟩

/-- At a common actual scale, an equal stored power determines the same stored
    prefix. It derives the inverse binary branches from the residue mod 3. -/
theorem common_value_prefix (y a b t y' a' b' t' u d e f : M.Num)
    (R : Rec M y a b t) (S : Rec M y' a' b' t') (Hu : PPow2M M u)
    (h4 : M.le (nv M 4) u) (hut : M.le u t) (hut' : M.le u t')
    (hd : ExtM M u a d) (he : ExtM M u a' e)
    (hf : ExtM M u b f) (hf' : ExtM M u b' f) : d=e := by
  let p := (imp (and (ppow2 (free 0)) (and (le (numeral 4) (free 0))
    (and (le (free 0) (free 1)) (le (free 0) (free 2)))))
    (all (free 0) fun d=>all (free 0) fun e=>all (free 0) fun f=>imp
      (and (ext (free 0) (free 3) d) (and (ext (free 0) (free 4) e)
        (and (ext (free 0) (free 5) f) (ext (free 0) (free 6) f)))) (eq d e))) 0
  let ns : NEnv M := fun i=>if i=0 then t else if i=1 then t' else if i=2 then a else if i=3 then a' else if i=4 then b else b'
  have H (u : M.Num) : Eval M (push u ns) s p ↔
    PPow2M M u→M.le (nv M 4) u→M.le u t→M.le u t'→
    ∀ d,M.le d u→∀ e,M.le e u→∀ f,M.le f u→
    ExtM M u a d→ExtM M u a' e→ExtM M u b f→ExtM M u b' f→d=e := by
    simp [p,ns,ppow2,PPow2M,mask,MaskM,pow2,Pow2M,pow4,Pow4M,lenBit,LenBitM,
      sqrtRel,SqrtM,rem,RemM,divides,DvdM,qr,QRM,ext,ExtM,sq,dbl,all,existsN,free,eq,le,lt,imp,iff,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,
      Eval,evalTerm,push,evalNatTerm_generic,nv,suc,strict,and_imp,iff_iff_implies_and_implies]
  have hh := strong_induction F HV s p ns u (by
    intro z IH
    apply (H z).mpr
    intro Hz hz4 hzt hzt' d hd e he f hf hD hE hF hF'
    by_cases hz : z=nv M 4
    · subst z
      exact (ext_unique F HV s _ _ _ _ hD R.startA).trans (ext_unique F HV s _ _ _ _ hE S.startA).symm
    · obtain ⟨v,Hv,hv4,hvz,hzEq⟩ := ppow2_root F HV s z Hz ⟨hz4,Ne.symm hz⟩
      have hvt := strict_le_trans F HV s _ _ _ hvz hzt
      have hvt' := strict_le_trans F HV s _ _ _ hvz hzt'
      have hr := rec_step_before F HV s y a b t v R Hv hv4 hvt
      have hs := rec_step_before F HV s y' a' b' t' v S Hv hv4 hvt'
      rw [hzEq] at hD hE hF hF'
      obtain ⟨d0,f0,r,hd0,hf0,hqr,hg⟩ := step_recover F HV s v a b d f hr hD hF
      obtain ⟨e0,f1,r',he0,hf1,hqr',hg'⟩ := step_recover F HV s v a' b' e f hs hE hF'
      have hp := record_pow2_value F HV s y a b t v f0 R Hv hv4 hvt.1 hf0
      have hp' := record_pow2_value F HV s y' a' b' t' v f1 S Hv hv4 hvt'.1 hf1
      obtain ⟨hfEq,hrEq⟩ := same_value_branch F HV s f0 f1 r r' f hp hp' hg hg'
      subst f1; subst r'
      have hEq := (H v).mp (IH v hvz) Hv hv4 hvt.1 hvt'.1 d0 (ext_qlimit _ _ _ hd0)
        e0 (ext_qlimit _ _ _ he0) f0 (ext_qlimit _ _ _ hf0) hd0 he0 hf0 hf1
      rw [hqr.1,hqr'.1,hEq])
  exact (H u).mp hh Hu h4 hut hut' d (ext_qlimit _ _ _ hd) e (ext_qlimit _ _ _ he)
    f (ext_qlimit _ _ _ hf) hd he hf hf'

/-- Any accepted terminal scale is the unique first doubly-exponential power
    above the stored value: y<t≤y². -/
theorem terminal_unique_of_value (y t t' : M.Num) (Ht : PPow2M M t) (Ht' : PPow2M M t')
    (hy : strict M y t) (hy' : strict M y t') (ht : M.le t (M.mul y y)) (ht' : M.le t' (M.mul y y)) : t=t' := by
  by_cases he:t=t'
  · exact he
  · rcases F.B10 t t' with h|h
    · have hsq := le_trans F HV s _ _ _ (ppow2_gap F HV s t t' Ht Ht' ⟨h,he⟩) ht'
      exact False.elim (hy.2 (F.B7 _ _ hy.1 (sq_le_cancel F HV s _ _ hsq)))
    · have hsq := le_trans F HV s _ _ _ (ppow2_gap F HV s t' t Ht' Ht ⟨h,Ne.symm he⟩) ht
      exact False.elim (hy'.2 (F.B7 _ _ hy'.1 (sq_le_cancel F HV s _ _ hsq)))

theorem terminal_four_le (y t : M.Num) (hy : strict M M.one y) (Ht : PPow2M M t) (hyT : strict M y t) :
    M.le (nv M 4) t := by
  have h2 := suc_le_of_strict F _ _ hy
  rw [← nv_two F HV s] at h2
  have h := le_strict_trans F HV s _ _ _ h2 hyT
  have h := pow2_gap F HV s _ _ (pow2_two F HV s) Ht.1 h
  rwa [nv_mul F] at h

theorem cn_inverse_functional (x x' y : M.Num) (H : Rel M cnExp s x y) (K : Rel M cnExp s x' y) : x=x' := by
  have h := (cnExp_eval_model M x y s).mp H
  have k := (cnExp_eval_model M x' y s).mp K
  by_cases hy:y=M.one
  · subst y
    exact ((cn_one_exact x).mp h).trans ((cn_one_exact x').mp k).symm
  · rcases h with ⟨_,he⟩|⟨a,_,b,_,_,_,_,hy1,hA,hB,hstep,t,ht,Ht,hD,hE⟩
    · exact False.elim (hy he)
    rcases k with ⟨_,he⟩|⟨a',_,b',_,_,_,_,hy1',hA',hB',hstep',t',ht',Ht',hD',hE'⟩
    · exact False.elim (hy he)
    let R : Rec M y a b t := ⟨Ht,ht,hA,hB,hstep⟩
    let S : Rec M y a' b' t' := ⟨Ht',ht',hA',hB',hstep'⟩
    have hyt := ext_lt M _ _ _ hE
    have hyt' := ext_lt M _ _ _ hE'
    have he := terminal_unique_of_value F HV s y t t' Ht Ht' hyt hyt' ht ht'
    subst t'
    exact common_value_prefix F HV s y a b t y a' b' t t x x' y R S Ht
      (terminal_four_le F HV s y t hy1 Ht hyt) (le_refl F _) (le_refl F _) hD hD' hE hE'

end ATGPaperIIICNBareInverse
#print axioms ATGPaperIIICNBareInverse.square_inj
#print axioms ATGPaperIIICNBareInverse.same_value_branch
#print axioms ATGPaperIIICNBareInverse.common_value_prefix
#print axioms ATGPaperIIICNBareInverse.terminal_unique_of_value
#print axioms ATGPaperIIICNBareInverse.terminal_four_le
#print axioms ATGPaperIIICNBareInverse.cn_inverse_functional
