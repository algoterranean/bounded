import PaperIPumpingSubtreeSize1076
import PaperIPumpingCopyDense1075
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIModEntail
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATG.PaperIPumpingPartition1075 ATG.PaperIPumpingCopyDense1075 ATG.PaperIPumpingCopyRank1075
open ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 2000000
variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem make_mask (R:RUN M)(N:M.Num)(X:M.Str)(hX:M.le (M.length X) N):
    ∃ D:Mask M N,D.X=X:=by
  obtain ⟨C,hC⟩:=run_implies_count_rows F HV ss R N X hX
  obtain ⟨t,ht⟩:=count_exists F HV ss hC (le_refl F N)
  exact ⟨⟨X,C,t,hC,ht⟩,rfl⟩

theorem make_copy_masks (R:RUN M)(N C lo hi lo' hi':M.Num)(P:M.Str):
    ∃ D:Masks M N,
      (∀ r,strict M r N→(M.bit r D.out.X↔Outside M C P lo hi r))∧
      (∀ r,strict M r N→(M.bit r D.ctx.X↔Middle M C P lo hi lo' hi' r))∧
      ∀ r,strict M r N→(M.bit r D.inn.X↔Inside M C P lo' hi' r):=by
  obtain ⟨X,hXL,hX⟩:=mask_create F HV ss C lo hi N P
  obtain ⟨Y,hYL,hY⟩:=mask_create F HV ss C lo' hi' N P
  obtain ⟨U,hUL,hU⟩:=comprehension_of_satisfies M HV (.not (.bit (.var 0) 0)) (fun _=>N) (fun _=>X) N
  obtain ⟨V,hVL,hV⟩:=comprehension_of_satisfies M HV
    (.and (.bit (.var 0) 0) (.not (.bit (.var 0) 1))) (fun _=>N) (pairEnv X Y) N
  obtain ⟨dO,hO⟩:=make_mask F HV ss R N U hUL
  obtain ⟨dC,hC⟩:=make_mask F HV ss R N V hVL
  obtain ⟨dI,hI⟩:=make_mask F HV ss R N Y hYL
  refine ⟨⟨dO,dC,dI⟩,?_,?_,?_⟩
  · intro r hr
    rw [hO,hU r hr]
    change ¬M.bit r X↔¬Inside M C P lo hi r
    exact not_congr (hX r hr)
  · intro r hr
    rw [hC,hV r hr]
    change M.bit r X∧¬M.bit r Y↔Inside M C P lo hi r∧¬Inside M C P lo' hi' r
    exact and_congr (hX r hr) (not_congr (hY r hr))
  · intro r hr
    rw [hI]
    exact hY r hr

#print axioms make_mask
#print axioms make_copy_masks
end
end ATG.PaperIPumpingCardinal1076
