import PaperIPumpingSubtreeEdges1076
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingPartition1075
open ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 3500000

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss
variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

theorem subtree_size (R:RUN M)(PH:PHP M){rt lo hi d a:M.Num}{Z C:M.Str}
    (hrt:strict M rt N)(hS:Span M (capM M q n N) P rt lo hi)(hd:M.add lo d=hi)
    (hZ:∀ r,strict M r N→(M.bit r Z↔Inside M (capM M q n N) P lo hi r))
    (HCZ:CountRows M N Z C)(ha:CountAt M N N a C):
    suc M a=M.add d d:=by
  let cap:=capM M q n N
  obtain ⟨X,hXL,hX⟩:=subtree_leaf_mask F HV ss cap lo hi N P
  obtain ⟨Y,hYL,hY⟩:=branch_mask_create F HV ss N cap lo hi P
  obtain ⟨V,hVL,hV⟩:=nonroot_mask_create F HV ss N cap lo hi rt P
  obtain ⟨E,hEL,hE,hBoth⟩:=duplicate_mask_create F HV ss N Y
  obtain ⟨G,_,hG⟩:=edge_table_create F HV ss N cap P
  obtain ⟨CX,hCX⟩:=run_implies_count_rows F HV ss R N X hXL
  obtain ⟨CY,hCY⟩:=run_implies_count_rows F HV ss R N Y hYL
  obtain ⟨CV,hCV⟩:=run_implies_count_rows F HV ss R N V hVL
  obtain ⟨CE,hCE⟩:=run_implies_count_rows F HV ss R (M.add N N) E hEL
  obtain ⟨x,hx⟩:=count_exists F HV ss hCX (le_refl F N)
  obtain ⟨y,hy⟩:=count_exists F HV ss hCY (le_refl F N)
  obtain ⟨v,hv⟩:=count_exists F HV ss hCV (le_refl F N)
  obtain ⟨e,he⟩:=count_exists F HV ss hCE (le_refl F (M.add N N))
  obtain ⟨e0,he0⟩:=count_exists F HV ss hCE (F.B8 N N)
  have hXd:=subtree_leaf_count F HV ss HC R PH hrt hS hd hX hCX hx
  have hUnion:M.add x y=a:=disjoint_union_prefix F HV ss hCX hCY HCZ
    (fun r hr=>by
      by_cases hI:Inside M cap P lo hi r
      · rcases leaf_or_fork F HV ss HC hr with hLf|⟨i,k,l,r',s,hFork,_⟩
        · have hNot:¬Field M cap P r 6 M.one:=fun h=> (one_positive F HV ss).2
            (field_unique' F HV ss HC hr 6 (by decide) hLf h)
          exact Or.inl ⟨(hX _ hr).mpr ⟨hI,hLf⟩,fun h=>hNot ((hY _ hr).mp h).2,(hZ _ hr).mpr hI⟩
        · have hNot:¬Leaf M cap P r:=fun h=>(one_positive F HV ss).2
            (field_unique' F HV ss HC hr 6 (by decide) h hFork.1)
          exact Or.inr (Or.inl ⟨fun h=>hNot ((hX _ hr).mp h).2,(hY _ hr).mpr ⟨hI,hFork.1⟩,(hZ _ hr).mpr hI⟩)
      · exact Or.inr (Or.inr ⟨fun h=>hI ((hX _ hr).mp h).1,fun h=>hI ((hY _ hr).mp h).1,
          fun h=>hI ((hZ _ hr).mp h)⟩))
    (le_refl F N) hx hy ha
  have hR:a=suc M v:=one_more_bit F HV ss hCV HCZ hrt
    (fun r hr=>⟨fun h=>by subst r;exact ⟨fun hb=>((hV _ hrt).mp hb).2 rfl,
        (hZ _ hrt).mpr ⟨lo,hi,hS,le_refl F _,le_refl F _⟩⟩,
      fun hne=>⟨fun h=>(hZ _ hr).mpr ((hV _ hr).mp h).1,fun h=>(hV _ hr).mpr ⟨(hZ _ hr).mp h,hne⟩⟩⟩) hv ha
  have he2:e=M.add y y:=repeated_segment_count F HV ss hCY hCE hBoth hy he0 he
  have hEV:e=v:=masked_bijection_eq F HV ss PH hCE hCV he hv
    (subtree_edge_bijection F HV ss HC R hrt hS hY hE hV hG)
  rw [←hEV,he2] at hR
  have hxy:M.add x y=suc M (M.add y y):=hUnion.trans hR
  have hxys:x=suc M y:=by
    rw [←suc_add F HV ss y y] at hxy
    exact add_cancel_right F HV ss _ _ _ hxy
  rw [←hXd,←hUnion,hxys]
  rw [suc_add F HV ss]
  rw [F.B4]
  rw [suc_add F HV ss]

#print axioms subtree_size
end
end ATG.PaperIPumpingCardinal1076
