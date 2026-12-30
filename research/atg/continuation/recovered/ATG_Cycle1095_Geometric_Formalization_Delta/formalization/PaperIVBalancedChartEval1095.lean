import PaperIVBalancedOriginalLOC1085
namespace ATG.PaperIVBalanced1095
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084 PaperIVBalanced1085
set_option maxHeartbeats 3000000

theorem marked_chart_selector (M:Model)(HV:Satisfies M V0.Axiom)(r:M.Num)(s:SEnv M):
    ∃ X, M.length X=suc M (suc M r) ∧ M.bit (suc M r) X ∧
      (∀ v,M.le v r→(tableM M r M.zero v X↔v=M.zero)) := by
  let F:=basic_facts M HV s
  let B:=suc M (suc M r)
  obtain ⟨X,hL,h⟩:=comprehension_of_satisfies M HV
    ((PaperI.NativeFormula.or (eq (free 0) zero) (eq (free 0) (dim (free 1)))) 0) (fun _=>r) s B
  have hb (u:M.Num)(hu:strict M u B):M.bit u X↔u=M.zero ∨ u=suc M r :=by
    simpa [PaperI.NativeFormula.or,eq,free,zero,dim,succ,Eval,evalTerm,push,evalNatTerm_generic,suc] using h u hu
  have hm:M.bit (suc M r) X :=
    (hb _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inr rfl)
  refine ⟨X,F.B7 _ _ hL (suc_le_of_strict F _ _ (F.L1 _ _ hm)),hm,?_⟩
  intro v hv
  unfold tableM indexM
  rw [zero_mul F HV s,zero_add F HV s]
  have hs:strict M v (suc M r):=(F.B11 _ _).mp hv
  rw [hb _ (strict_le_trans F HV s _ _ _ hs (le_suc F _ _ (le_refl F _)))]
  exact ⟨fun h=>h.resolve_right hs.2,Or.inl⟩

theorem chart_original_eq (M:Model)(HV:Satisfies M V0.Axiom)(r m:M.Num)(s:SEnv M)(X:M.Str)
    (hsel:∀ v,M.le v r→(tableM M r M.zero v X↔v=M.zero)):
    OriginalLocalOpt M r r m m M.zero M.one s s X X ↔ ∃ W,GateWitness M r m s W := by
  let F:=basic_facts M HV s
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hcur,hnext,hopt⟩
    exact ⟨B,hB⟩
  · rintro ⟨W,hW⟩
    refine ⟨W,W,W,hW,hW,hW,fun i _=>Iff.rfl,?_,?_⟩
    · intro i hi v hv hbit
      have hi0:i=M.zero:=F.B7 _ _ hi (F.B9 _)
      subst i
      have hv0:v=M.zero:=(hsel v hv).mp hbit
      subst v
      exact Iff.rfl
    · rintro ⟨j,hj,hn,hp,_⟩
      exact hn hp

theorem chart_gate_rank (M:Model)(HV:Satisfies M V0.Axiom)(r m:M.Num)(s:SEnv M)(hWF:GateWF M r m s):
    ∃ D q O, Eval M (numEnv D q) (strEnv O O) sparseInput ∧
      (Holds M (numEnv D q) (fun _=>O) sparseRankOnly ↔ ∃ W,GateWitness M r m s W) :=by
  let F:=basic_facts M HV s
  obtain ⟨X,_,_,hsel⟩:=marked_chart_selector M HV r s
  have hS:SelectorWF M r M.zero X :=by
    intro i hi
    have hi0:i=M.zero:=F.B7 _ _ hi (F.B9 _)
    subst i
    exact ⟨M.zero,F.B9 _,(hsel _ (F.B9 _)).mpr rfl,fun v hv hb=>(hsel v hv).mp hb⟩
  have h1:suc M M.zero=M.one:=zero_add F HV s _
  have hP:PrefixSelectorWF M r M.one X :=by
    intro i hi
    have hi':strict M i (suc M M.zero):=by rw [h1];exact hi
    exact hS i ((F.B11 _ _).mpr hi')
  obtain ⟨rp,D,O,hR,hD,hinput,hiff⟩:=internal_original_loc_sparse M HV s s r r m m M.zero M.one X X
    (F.B9 _) (F.B9 _) hWF hWF hS hP ((hsel _ (F.B9 _)).mpr rfl)
  exact ⟨D,_,O,hinput,hiff.trans (chart_original_eq M HV r m s X hsel)⟩

#print axioms marked_chart_selector
#print axioms chart_original_eq
#print axioms chart_gate_rank
end ATG.PaperIVBalanced1095
