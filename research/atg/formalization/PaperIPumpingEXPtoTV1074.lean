import PaperIPumpingNumericMCV1074
namespace ATG.PaperIPumpingNumericCode1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBare ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
open ATG.GuardedResourcePrograms PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem rule_initial {g d cap r x : M.Num} (hx:strict M x g) :
    RuleEval M mcRule (mcParams M g d cap) s x r↔M.bit x (s 2) := by
  rw [mcRule_sem]
  constructor
  · rintro ⟨z,u,hz,hu,he,H⟩
    have hEq:M.add (M.mul M.zero g) x=M.add (M.mul z g) u:=by rwa [zero_mul F HV s,zero_add F HV s]
    obtain ⟨hz0,heU⟩:=rect_unique_general F HV s _ _ _ _ _ hx hu hEq
    subst z;subst u
    rcases H with ⟨_,hX⟩|⟨k,_,heK,_⟩
    · exact hX
    · exact False.elim (F.B1 _ heK)
  · intro hX
    exact ⟨M.zero,x,F.B9 _,hx,by rw [zero_mul F HV s,zero_add F HV s],Or.inl ⟨rfl,hX⟩⟩

theorem rule_later {g d cap r z x : M.Num} (hz:strict M z d) (hx:strict M x g) :
    RuleEval M mcRule (mcParams M g d cap) s (M.add (M.mul (suc M z) g) x) r↔
      mcEval M s g cap r z x := by
  rw [mcRule_sem]
  constructor
  · rintro ⟨j,u,hj,hu,he,H⟩
    obtain ⟨hJ,hU⟩:=rect_unique_general F HV s _ _ _ _ _ hx hu he
    subst j;subst u
    rcases H with ⟨h0,_⟩|⟨k,hk,hEq,hE⟩
    · exact False.elim (F.B1 _ h0)
    · exact (F.B2 _ _ hEq) ▸ hE
  · intro H
    exact ⟨suc M z,x,suc_le_of_strict F _ _ hz,hx,rfl,Or.inr ⟨z,hz.1,rfl,H⟩⟩

theorem code_mcvp (g d : M.Num) (H:PowerTotal M s) :
    ∃ Y,MCVPView M g d (s 0) (s 1) (s 2) Y := by
  let t:=M.mul (suc M d) g
  obtain ⟨cap,hCap⟩:=H t
  obtain ⟨C,c,hC,hBound,hCode⟩:=bounded_causal_numeric_recursion F HV s mcRule (mcParams M g d cap) t H
  have hEq: C=cap:=(cn_graphLaws M HV s).functional _ _ _ hC hCap
  subst C
  obtain ⟨Y,hY⟩:=mc_project F HV s g d c cap
  refine ⟨Y,?_⟩
  intro x hx z hz
  have hI:strict M x t:=by
    have he:=rect_inside_general F HV s M.zero d x g (F.B9 _) hx
    rw [zero_mul F HV s,zero_add F HV s] at he
    exact he
  obtain ⟨p,r,hp,hr,hP,hR,hRule,hPrefix⟩:=code_prefix_exists F HV s hCode hI
  have hInit: M.bit (pairM M M.zero x) Y↔M.bit x (s 2) := by
    rw [hY _ _ (F.B9 _) hx,zero_mul F HV s,zero_add F HV s,hRule,rule_initial F HV s hx]
  refine ⟨hInit,?_⟩
  let j:=M.add (M.mul (suc M z) g) x
  have hj:strict M j t:=rect_inside_general F HV s _ _ _ _ (suc_le_of_strict F _ _ hz) hx
  obtain ⟨p',r',hp',hr',hP',hR',hRule',hPrefix'⟩:=code_prefix_exists F HV s hCode hj
  have hPrev (u : M.Num) (hu:strict M u g) :
      M.bit (pairM M z u) Y↔NumericBit M s cap r' (M.add (M.mul z g) u) := by
    have hLt:strict M (M.add (M.mul z g) u) j:=
      strict_le_trans F HV s _ _ _ (rect_inside_general F HV s z z u g (le_refl F _) hu) (F.B8 _ _)
    exact (hY _ _ hz.1 hu).trans (hPrefix' _ hLt)
  rw [hY _ _ (suc_le_of_strict F _ _ hz) hx,hRule',rule_later F HV s hz hx]
  unfold mcEval
  constructor
  · rintro (⟨hG,hAll⟩|⟨hG,u,hu,hE,hU⟩)
    · exact Or.inl ⟨hG,fun u hu hE=>(hPrev _ hu).mpr (hAll _ hu hE)⟩
    · exact Or.inr ⟨hG,u,hu,hE,(hPrev _ hu).mpr hU⟩
  · rintro (⟨hG,hAll⟩|⟨hG,u,hu,hE,hU⟩)
    · exact Or.inl ⟨hG,fun u hu hE=>(hPrev _ hu).mp (hAll _ hu hE)⟩
    · exact Or.inr ⟨hG,u,hu,hE,(hPrev _ hu).mp hU⟩

omit F HV s in
theorem power_total_env (M : Model) (s t : SEnv M) (H:PowerTotal M s) : PowerTotal M t := by
  intro i
  obtain ⟨p,hP⟩:=H i
  exact ⟨p,(rel_env M cnExp cnExp_scoped s t i p).mp hP⟩

omit F HV s in
theorem EXP_implies_TV0 (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M)
    (H:Holds M n s ATG.PaperIPumpingPower1072.EXP) : Satisfies M TV0Axiom := by
  have hP:PowerTotal M s:=(ATG.PaperIPumpingPower1072.EXP_semantics _ _ _).mp H
  intro p hp n' s'
  rcases hp with hp|rfl
  · exact HV p hp n' s'
  · obtain ⟨Y,hY⟩:=code_mcvp (basic_facts M HV s') HV s' (n' 0) (n' 1) (power_total_env M s s' hP)
    exact ⟨Y,(mcvpView_exact M n' (push Y s')).mpr hY⟩

#print axioms rule_initial
#print axioms rule_later
#print axioms code_mcvp
#print axioms power_total_env
#print axioms EXP_implies_TV0
end
end ATG.PaperIPumpingNumericCode1074
