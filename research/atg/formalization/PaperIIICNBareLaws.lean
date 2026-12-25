import PaperIIICNBareTotal

namespace ATGPaperIIICNBareLaws
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBarePPow ATGPaperIIICNBareRecords
open ATGPaperIIICNBareInverse ATGPaperIIICNBareAppend ATGPaperIIICNBareTotal

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem normal_step_false (x y a b t : M.Num) (H : Normal M x y a b t) :
    Rel M cnExp s (M.add x x) (M.mul y y) :=
  normal_graph F HV s _ _ _ _ _ (normal_append F HV s x y a b t H false)

theorem normal_step_true (x y a b t : M.Num) (H : Normal M x y a b t) :
    Rel M cnExp s (suc M (M.add x x)) (M.mul (nv M 2) (M.mul y y)) := by
  rw [two_mul F HV s]
  exact normal_graph F HV s _ _ _ _ _ (normal_append F HV s x y a b t H true)

theorem next_square_double (u : M.Num) :
    M.mul (M.mul (nv M 2) u) (M.mul (nv M 2) u)=
      M.mul (nv M 2) (M.mul (nv M 2) (M.mul u u)) := by
  repeat rw [two_mul F HV s]
  rw [add_mul F HV s,mul_add F HV s]

theorem suc_double (x : M.Num) :
    M.add (suc M x) (suc M x)=suc M (suc M (M.add x x)) := by
  rw [F.B4,suc_add F HV s]

/-- Forward doubling proved by bounded strong induction on available power
    values. The induction assertion is a literal bounded number formula.
    If y=u², the two next bits are adjacent. If y=2u², doubling gives
    (2u)² and the smaller-power induction supplies the carry. -/
theorem cn_adjacent_exists (y : M.Num) (Hy : Pow2M M y) :
    ∃ x,M.le x y ∧ Rel M cnExp s x y ∧ Rel M cnExp s (suc M x) (M.mul (nv M 2) y) := by
  let p := (imp (pow2 (free 0)) (existsN (free 0) fun x=>
    and (GraphAt cnExp x (free 0)) (GraphAt cnExp (succ x) (mul (numeral 2) (free 0))))) 0
  let ns : NEnv M := fun _=>M.zero
  have he (y : M.Num) : Eval M (push y ns) s p ↔
      (Pow2M M y→∃ x,M.le x y ∧ Rel M cnExp s x y ∧ Rel M cnExp s (suc M x) (M.mul (nv M 2) y)) := by
    simp only [p,ns,pow2,Pow2M,divides,DvdM,all,existsN,free,eq,lt,imp,mul,succ,
      PaperI.NativeFormula.and,zero,one,numeral,Eval,evalTerm,push,evalNatTerm_generic,nv,strict]
    constructor
    · intro H hp
      obtain ⟨x,hx,ha,hb⟩ := H hp
      exact ⟨x,hx,(graphAt_eval M cnExp _ _ _ _ _).mp ha,(graphAt_eval M cnExp _ _ _ _ _).mp hb⟩
    · intro H hp
      obtain ⟨x,hx,ha,hb⟩ := H hp
      exact ⟨x,hx,(graphAt_eval M cnExp _ _ _ _ _).mpr ha,(graphAt_eval M cnExp _ _ _ _ _).mpr hb⟩
  have hh := strong_induction F HV s p ns y (by
    intro t IH
    apply (he t).mpr
    intro Ht
    by_cases h1:t=M.one
    · subst t
      refine ⟨M.zero,F.B9 _,cn_zero M s,?_⟩
      rw [mul_one F HV s,suc,zero_add F HV s]
      exact normal_graph F HV s _ _ _ _ _ (normal_base F HV s)
    · have ht1 : strict M M.one t := ⟨one_le_positive F HV s t Ht.1,Ne.symm h1⟩
      have h2 := suc_le_of_strict F _ _ ht1
      rw [← nv_two F HV s] at h2
      by_cases h2':t=nv M 2
      · subst t
        have H0 := normal_base F HV s
        have H1 := normal_append F HV s M.one (nv M 2) (nv M 4) (nv M 8) (nv M 4) H0 false
        refine ⟨M.one,ht1.1,normal_graph F HV s _ _ _ _ _ H0,?_⟩
        exact normal_step_false F HV s _ _ _ _ _ H0
      · obtain ⟨u,Hu,hu1,hut,bit,hY⟩ := square_or_double_reduce F HV s t Ht ⟨h2,Ne.symm h2'⟩
        obtain ⟨x,a,b,v,H0⟩ := normal_total F HV s u Hu hu1
        cases bit with
        | false=>
          have ht0 : t=M.mul u u := hY
          subst t
          have H1 := normal_append F HV s x u a b v H0 false
          exact ⟨M.add x x,H1.xBound,normal_step_false F HV s x u a b v H0,
            normal_step_true F HV s x u a b v H0⟩
        | true=>
          have ht0 : t=M.add (M.mul u u) (M.mul u u) := hY
          obtain ⟨j,hj,ha,hb⟩ := (he u).mp (IH u hut) Hu
          have hxj := cn_inverse_functional F HV s x j u (normal_graph F HV s _ _ _ _ _ H0) ha
          subst j
          let w := M.mul (nv M 2) u
          have Hw := (pow2_double_iff F HV s u).mp Hu
          have huw : M.le u w := mul_le_of_pos_left F HV s _ _ (two_positive F)
          have hw1 := strict_le_trans F HV s _ _ _ hu1 huw
          obtain ⟨x',a',b',v',H2⟩ := normal_total F HV s w Hw hw1
          have hx' := cn_inverse_functional F HV s x' (suc M x) w
            (normal_graph F HV s _ _ _ _ _ H2) hb
          subst x'
          have H1 := normal_append F HV s x u a b v H0 true
          have Hnew := normal_step_false F HV s (suc M x) w a' b' v' H2
          have hval : M.mul w w=M.mul (nv M 2) t := by
            unfold w
            rw [next_square_double F HV s,ht0,← two_mul F HV s (M.mul u u)]
          have hnext : Rel M cnExp s (suc M (suc M (M.add x x))) (M.mul (nv M 2) t) := by
            rw [suc_double F HV s,hval] at Hnew
            exact Hnew
          have hfirst : Rel M cnExp s (suc M (M.add x x)) t := by
            rw [ht0]
            simpa only [two_mul F HV s] using normal_step_true F HV s _ _ _ _ _ H0
          exact ⟨suc M (M.add x x),ht0.symm ▸ H1.xBound,hfirst,hnext⟩)
  exact (he y).mp hh Hy

theorem cn_forward (x y : M.Num) (H : Rel M cnExp s x y) :
    Rel M cnExp s (suc M x) (M.add y y) := by
  obtain ⟨j,hj,h,Hnext⟩ := cn_adjacent_exists F HV s y (cn_image_pow2 F HV s x y H)
  have he := cn_inverse_functional F HV s j x y h H
  subst j
  rwa [two_mul F HV s] at Hnext

theorem cn_backward (x y : M.Num) (H : Rel M cnExp s (suc M x) y) :
    ∃ w,M.le w y ∧ Rel M cnExp s x w ∧ y=M.add w w := by
  have Hy := cn_image_pow2 F HV s _ _ H
  have hy1 : strict M M.one y := by
    refine ⟨one_le_positive F HV s y Hy.1,?_⟩
    intro h
    rw [← h] at H
    have hh := (cn_one_exact (suc M x)).mp ((cnExp_eval_model M _ _ s).mp H)
    exact F.B1 x hh
  obtain ⟨w,Hw,he,hwy⟩ := pow2_half F HV s y Hy hy1
  obtain ⟨j,hj,hT⟩ := cn_graph_exists F HV s w Hw
  have hh := cn_forward F HV s j w hT
  rw [← two_mul F HV s,← he] at hh
  have hEq := F.B2 j x (cn_inverse_functional F HV s _ _ _ hh H)
  subst j
  exact ⟨w,hwy.1,hT,by rwa [two_mul F HV s] at he⟩

omit F HV s in
theorem cn_graphLaws (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    GraphLaws M cnExp s := by
  let F := basic_facts M HV s
  exact ⟨cn_zero M s,cn_positive F HV s,cn_functional F HV s,cn_forward F HV s,cn_backward F HV s⟩

omit F HV s in
theorem cn_pureBL_iff_blWitness (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (y h : M.Num) :
    Eval M (pairEnv y h) s (pureBL cnExp (free 0) (free 1) 0) ↔
    ∃ Z,Eval M (pairEnv y h) (fun _=>Z) ATGPaperIIIBitGuard.blFormula :=
  pureBL_iff_blWitness (basic_facts M HV s) HV s cnExp cnExp_scoped (cn_graphLaws M HV s) y h

omit F HV s in
theorem cn_bitlength_total_bare (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (y : M.Num) :
    ∃ h,M.le h (suc M y) ∧ ∃ Z,Eval M (pairEnv y h) (fun _=>Z) ATGPaperIIIBitGuard.blFormula :=
  blWitness_total_from_graph (basic_facts M HV s) HV s cnExp (cn_graphLaws M HV s) y

omit F HV s in
theorem cnPureH_iff_certificateH_bare (M : Model) (HV : Satisfies M V0.Axiom) (m p d : Nat) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureH cnExp m p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (ATGPaperIIIBitGuard.H m p d)) :=
  pureH_iff_H M HV cnExp cnExp_scoped (cn_graphLaws M HV) m p d

end ATGPaperIIICNBareLaws
#print axioms ATGPaperIIICNBareLaws.normal_step_false
#print axioms ATGPaperIIICNBareLaws.normal_step_true
#print axioms ATGPaperIIICNBareLaws.next_square_double
#print axioms ATGPaperIIICNBareLaws.suc_double
#print axioms ATGPaperIIICNBareLaws.cn_adjacent_exists
#print axioms ATGPaperIIICNBareLaws.cn_forward
#print axioms ATGPaperIIICNBareLaws.cn_backward
#print axioms ATGPaperIIICNBareLaws.cn_graphLaws
#print axioms ATGPaperIIICNBareLaws.cn_pureBL_iff_blWitness
#print axioms ATGPaperIIICNBareLaws.cn_bitlength_total_bare
#print axioms ATGPaperIIICNBareLaws.cnPureH_iff_certificateH_bare
