import TV0ActualMCVP
namespace ATG.PaperIVMCVPChartRead1096
open ATG.TwoSorted FullFormula ATG.MonotoneTV0 ATG.GuardedResourcePrograms
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
def spanM (M:Model)(g:M.Num):M.Num := M.add M.one (M.mul (nv M 3) g)
def blockM (M:Model)(g z x:M.Num):M.Num := M.add (M.add M.one g) (M.mul (M.add (M.mul z g) x) (spanM M g))
def initM (M:Model)(x:M.Num):M.Num := M.add (nv M 2) x
def finalM (M:Model)(g z x:M.Num):M.Num := M.add (blockM M g z x) (spanM M g)
def spanE (g:E):E := add one (mul (numeral 3) g)
def blockE (g z x:E):E := add (add one g) (mul (add (mul z g) x) (spanE g))
def initE (x:E):E := add (numeral 2) x
def finalE (g z x:E):E := add (blockE g z x) (spanE g)
def ChartRead (M:Model)(W:M.Str)(g z x:M.Num):Prop :=
  (z=M.zero ∧ M.bit (initM M x) W) ∨ ∃ t,M.le t z ∧ suc M t=z ∧ M.bit (finalM M g t x) W
def chartReadBit (g z x:E):P :=
  or (and (eq z zero) (bit (initE x) 0)) (existsN z fun t=>and (eq (succ t) z) (bit (finalE g t x) 0))
def chartProjection : Formula :=
  let k:=free 0
  let g:=free 1
  let d:=free 2
  (or (eq k (pairE d g)) (existsN d fun z=>existsN g fun x=>and (lt x g)
      (and (eq k (pairE z x)) (chartReadBit g z x)))) 0
theorem chart_projection_sem (M:Model)(n:NEnv M)(W:M.Str) :
    Eval M n (fun _=>W) chartProjection ↔
      n 0=pairM M (n 2) (n 1) ∨ ∃ z,M.le z (n 2) ∧ ∃ x,M.le x (n 1) ∧
        strict M x (n 1) ∧ n 0=pairM M z x ∧ ChartRead M W (n 1) z x :=by
  simp only [chartProjection,chartReadBit,ChartRead,spanE,blockE,initE,finalE,spanM,blockM,initM,finalM,
    PaperI.NativeFormula.or,PaperI.NativeFormula.and,eq,lt,bit,zero,one,add,mul,succ,free,existsN,Eval,evalTerm,push,pairE,pairT_model,evalNatTerm_generic,numeral,nv,strict,suc,Nat.zero_add]
/-- Extract an actual marked old-language MCVP history word from the rectangular chart witness. -/
theorem project_chart_history (M:Model)(HV:Satisfies M V0.Axiom)(g d:M.Num)(W:M.Str):
    ∃ Y,M.length Y=suc M (pairM M d g) ∧ M.bit (pairM M d g) Y ∧
      ∀ z,M.le z d→∀ x,strict M x g→(M.bit (pairM M z x) Y↔ChartRead M W g z x) :=by
  let s:SEnv M:=fun _=>W
  let n:NEnv M:=pairEnv g d
  let F:=basic_facts M HV s
  let B:=suc M (pairM M d g)
  obtain ⟨Y,hL,h⟩:=comprehension_of_satisfies M HV chartProjection n s B
  have hsem(k:M.Num)(hk:strict M k B):M.bit k Y↔k=pairM M d g∨
      ∃ z,M.le z d∧∃ x,M.le x g∧strict M x g∧k=pairM M z x∧ChartRead M W g z x :=by
    exact (h k hk).trans (chart_projection_sem M (push k n) W)
  have hm:M.bit (pairM M d g) Y:=
    (hsem _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  refine ⟨Y,F.B7 _ _ hL (suc_le_of_strict F _ _ (F.L1 _ _ hm)),hm,?_⟩
  intro z hz x hx
  have hb:strict M (pairM M z x) B:=(F.B11 _ _).mp (pairM_mono F HV s _ _ _ _ hz hx.1)
  rw [hsem _ hb]
  constructor
  · rintro (he|⟨z',_,x',_,hx',he,hr⟩)
    · exact False.elim (hx.2 ((pairM_injective F HV s _ _ _ _ he).2))
    · obtain ⟨e1,e2⟩:=pairM_injective F HV s _ _ _ _ he
      subst z' x';exact hr
  · intro hr
    exact Or.inr ⟨z,hz,x,hx.1,hx,rfl,hr⟩
theorem chart_read_initial (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(g x:M.Num):
    ChartRead M W g M.zero x↔M.bit (initM M x) W :=by
  let F:=basic_facts M HV (fun _=>W)
  constructor
  · rintro (⟨_,h⟩|⟨t,_,he,_⟩)
    · exact h
    · exact False.elim (F.B1 t he)
  · intro h
    exact Or.inl ⟨rfl,h⟩
theorem chart_read_successor (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(g z x:M.Num):
    ChartRead M W g (suc M z) x↔M.bit (finalM M g z x) W :=by
  let F:=basic_facts M HV (fun _=>W)
  constructor
  · rintro (⟨he,_⟩|⟨t,_,he,h⟩)
    · exact False.elim (F.B1 z he)
    · have ht:=F.B2 t z he
      subst t
      exact h
  · intro h
    exact Or.inr ⟨z,le_suc F z z (le_refl F z),rfl,h⟩
theorem chart_to_mcvp_view (M:Model)(HV:Satisfies M V0.Axiom)(g d:M.Num)(E G I W:M.Str)
    (hInit:∀ x,strict M x g→(M.bit (initM M x) W↔M.bit x I))
    (hAnd:∀ z,strict M z d→∀ x,strict M x g→M.bit (pairM M (suc M z) x) G→
      (M.bit (finalM M g z x) W↔∀ u,strict M u g→M.bit (pairM M (pairM M z u) x) E→ChartRead M W g z u))
    (hOr:∀ z,strict M z d→∀ x,strict M x g→¬M.bit (pairM M (suc M z) x) G→
      (M.bit (finalM M g z x) W↔∃ u,strict M u g∧M.bit (pairM M (pairM M z u) x) E∧ChartRead M W g z u)):
    ∃ Y,MCVPView M g d E G I Y :=by
  let F:=basic_facts M HV (fun _=>W)
  obtain ⟨Y,_,_,hproj⟩:=project_chart_history M HV g d W
  refine ⟨Y,?_⟩
  intro x hx z hz
  have hInit':M.bit (pairM M M.zero x) Y↔M.bit x I:=
    (hproj _ (F.B9 _) x hx).trans ((chart_read_initial M HV W g x).trans (hInit x hx))
  have hNext:M.bit (pairM M (suc M z) x) Y↔M.bit (finalM M g z x) W:=
    (hproj _ (suc_le_of_strict F _ _ hz) x hx).trans (chart_read_successor M HV W g z x)
  refine ⟨hInit',?_⟩
  rw [hNext]
  by_cases hG:M.bit (pairM M (suc M z) x) G
  · rw [hAnd z hz x hx hG]
    simp only [hG,true_and,not_true_eq_false,false_and,or_false]
    exact ⟨fun h u hu he=>(hproj z hz.1 u hu).mpr (h u hu he),
      fun h u hu he=>(hproj z hz.1 u hu).mp (h u hu he)⟩
  · rw [hOr z hz x hx hG]
    simp only [hG,false_and,not_false_eq_true,true_and,false_or]
    exact ⟨fun ⟨u,hu,he,hv⟩=>⟨u,hu,he,(hproj z hz.1 u hu).mpr hv⟩,
      fun ⟨u,hu,he,hv⟩=>⟨u,hu,he,(hproj z hz.1 u hu).mp hv⟩⟩
#print axioms chart_projection_sem
#print axioms project_chart_history
#print axioms chart_read_initial
#print axioms chart_read_successor
#print axioms chart_to_mcvp_view
end ATG.PaperIVMCVPChartRead1096
