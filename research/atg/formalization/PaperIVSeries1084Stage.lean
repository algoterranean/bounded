import PaperIVSeries1084Pow

namespace ATG.PaperIVSeries1084
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem stage_literal_numeric (N : NEnv listModel) (S : SEnv listModel)
    (k h t i : E) (d : Nat)
    (hk : Stable k d) (hh : Stable h d) (ht : Stable t d) (hi : Stable i d)
    (hK:0<ev N S k d) (hI:ev N S i d<ev N S t d)
    (small : ∀ r<8+ev N S t d*(15+12*ev N S h d),
      val (ev N S k d) (S 0) r<2^ev N S k d)
    (h0:val (ev N S k d) (S 0) 4=0)
    (h1:val (ev N S k d) (S 0) 3=1)
    (h10:val (ev N S k d) (S 0) 6=10)
    (heval : Eval listModel N S (stageLiteral k h t i d)) :
    StageNumeric (ev N S t d) (ev N S h d) (val (ev N S k d) (S 0)) (ev N S i d) := by
  let K:=ev N S k d
  let H:=ev N S h d
  let T:=ev N S t d
  let I:=ev N S i d
  let F:=val K (S 0)
  have hsmall (r : Nat) (hr:r<8) : F r<2^K := small _ (by omega)
  have hs (j : Nat) (hj:j<15) : F (stageAddr H I j)<2^K :=
    small _ (stage_addr_small _ _ _ _ hI (by omega))
  simp only [stageLiteral,ev_conj_cons,ev_conj_nil,and_true,ev_imp,ev_not,ev_lt,ev_eq,
    eval_opEqual,eval_opLess,ev_stage,ev_num,ev_succ] at heval
  obtain ⟨hm,ha,hcap,hq,hpi,hpo,hstep,hfinal⟩:=heval
  have hmul := eval_opMul_value _ _ _ _ _ _ _ _
    (by simpa only [ev_num] using hsmall 2 (by decide))
    (by simpa only [ev_stage] using hs 1 (by decide)) hm
  have hadd := eval_opAdd_value _ _ _ _ _ _ _ _ ha
  simp only [ev_stage,ev_num,h1] at hmul hadd
  rw [h10] at hcap
  rw [h0] at hq
  refine ⟨hmul,hadd.symm,Nat.le_of_not_gt hcap,hq,
    pow_literal_numeric N S k h t i d false hk hh ht hi hK hI small h0 h1 h10 hpi,
    pow_literal_numeric N S k h t i d true hk hh ht hi hK hI small h0 h1 h10 hpo,?_,?_⟩
  · intro hj
    obtain ⟨hless,hd,hrem,hm,ha,hnext⟩:=hstep hj
    have hdiv := eval_opDivMod_value _ _ _ _ _ _ _ _ _
      (by simpa only [ev_stage] using hs 6 (by decide))
      (by simpa only [ev_stage] using hs 1 (by decide)) hd
    have hm' := eval_opMul_value _ _ _ _ _ _ _ _
      (by simpa only [ev_stage] using hs 0 (by decide))
      (by simpa only [ev_stage] using hs 6 (by decide)) hm
    have ha' := eval_opAdd_value _ _ _ _ _ _ _ _ ha
    simp only [ev_stage,ev_num,ev_succ,h1] at hdiv hm' ha'
    exact ⟨hless,hdiv.1,hdiv.2,hrem.trans h0,hm',ha'.symm,hnext⟩
  · intro hj
    obtain ⟨hpass,hm0,hm1,hd0,hd1,ha⟩:=hfinal hj
    have hm0' := eval_opMul_value _ _ _ _ _ _ _ _
      (by simpa only [ev_num] using hsmall 0 (by decide))
      (by simpa only [ev_stage] using hs 0 (by decide)) hm0
    have hm1' := eval_opMul_value _ _ _ _ _ _ _ _
      (by simpa only [ev_num] using hsmall 1 (by decide))
      (by simpa only [ev_stage] using hs 0 (by decide)) hm1
    have hd0' := eval_opDivMod_value _ _ _ _ _ _ _ _ _
      (by simpa only [ev_stage] using hs 11 (by decide))
      (by simpa only [ev_stage] using hs 1 (by decide)) hd0
    have hd1' := eval_opDivMod_value _ _ _ _ _ _ _ _ _
      (by simpa only [ev_stage] using hs 12 (by decide))
      (by simpa only [ev_stage] using hs 1 (by decide)) hd1
    have ha' := eval_opAdd_value _ _ _ _ _ _ _ _ ha
    simp only [ev_num,ev_stage] at hm0' hm1' hd0' hd1' ha'
    exact ⟨hpass,hm0',hm1',hd0'.1,hd0'.2,hd1'.1,hd1'.2,ha'.symm⟩

end ATG.PaperIVSeries1084
