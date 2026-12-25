import PaperIVBalancedCmpBridge1085

/-! Internal combined N,C,C and comparator pipeline. The only source
data are two gate descriptors, actual N-output and C-cost selectors,
and a zero-coordinate index. No comparator or link descriptor supplied.
The emitted sparse rank target is real bounded model data. -/
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

def withCost {M:Model} (s q:SEnv M):SEnv M:=fun j=>if j=4 then s 9 else q j

theorem withCost_index (M:Model) (s q:SEnv M) (r w:M.Num) :
    CostWF M r w (withCost s q) ↔ CostWF M r w (withCost s s) := by
  unfold CostWF withCost; simp

theorem withCost_WF (M:Model) (s q:SEnv M) (rp m:M.Num) :
    GateWF M rp m (withCost s q) ↔ GateWF M rp m q := by
  unfold GateWF Triple withCost; simp

theorem withCost_old_checks (M:Model) (s q:SEnv M) (rp m:M.Num) (W:M.Str) :
    CmpOldChecks M rp m (withCost s q) W ↔ CmpOldChecks M rp m q W := by
  unfold CmpOldChecks Triple GateSem withCost; simp

theorem withCost_trace (M:Model) (s q:SEnv M) (rp r w:M.Num) (W:M.Str) :
    CmpTrace M rp r w (withCost s q) W ↔ CmpTrace M rp r w (withCost s s) W := by
  unfold CmpTrace withCost; simp

/-- Full source-side compiler from two padded literal circuits and
output selectors to the actual sparse rank target, via all constructed
intermediate descriptors. The residual semantic target is precisely
the combined block/link gate checks and the actual comparator trace. -/
theorem internal_loc_comparator_sparse (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (r m e w z:M.Num) (he:M.le e r)
    (hWF:∀ g,M.le g (nv M 2)→GateWF M r m (which s g))
    (hNext:NextWF M r e (withNext s s))
    (hCost:CostWF M r w (withCost s s)) (hz:strict M z (blockAreaM M r)) :
    ∃ rp B G C Q I R O,
      suc M rp=blockAreaM M r ∧ BlockEmit M r m s B ∧
      GlueEmit M rp r (blockCountM M m) e z (withNext s B) G ∧
      CmpEmit M rp r (glueCountM M (blockCountM M m) e) w (withCost s G) C ∧
      PinnedSource M (cmpMaxM M rp w) (cmpCountM M (glueCountM M (blockCountM M m) e) w) z M.zero C Q ∧
      GateWord M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M m) e) w)) Q I ∧
      suc M R=rectAreaM M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M m) e) w)) ∧
      EmittedWord M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M m) e) w)) I O ∧
      Eval M (numEnv R (outRowsM M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M m) e) w)))) (strEnv O O) sparseInput ∧
      (Holds M (numEnv R (outRowsM M (cmpMaxM M rp w) (pinRows M (cmpCountM M (glueCountM M (blockCountM M m) e) w)))) (fun _=>O) sparseRankOnly ↔
        ∃ W,VLayout M (cmpMaxM M rp w) W ∧ CmpOldChecks M rp (glueCountM M (blockCountM M m) e) G W ∧
          CmpTrace M rp r w (withCost s s) W ∧ ¬M.bit z W) := by
  let F:=basic_facts M HV s
  obtain ⟨rp,B,hD,hB,hBW⟩:=uniform_three_block_compiler M HV s r m hWF
  rw [←hD] at hz
  have hz':M.le z rp:=(F.B11 _ _).mpr hz
  have hN:NextWF M r e (withNext s B):=(withNext_index M s B r e).mpr hNext
  obtain ⟨G,hG,hGW⟩:=glue_uniform_compiler M HV (withNext s B) rp r (blockCountM M m) e z
    hD he hz' ((withNext_WF M s B rp (blockCountM M m)).mpr hBW) hN
  have hC:CostWF M r w (withCost s G):=(withCost_index M s G r w).mpr hCost
  obtain ⟨C,Q,I,R,O,hCE,hQ,hI,hR,hO,hS,hE⟩:=uniform_cmp_sparse M HV (withCost s G) rp r
    (glueCountM M (blockCountM M m) e) w z hD hz'
    ((withCost_WF M s G rp (glueCountM M (blockCountM M m) e)).mpr hGW) hC
  refine ⟨rp,B,G,C,Q,I,R,O,hD,hB,hG,hCE,hQ,hI,hR,hO,hS,hE.trans ?_⟩
  apply exists_congr
  intro W
  rw [withCost_old_checks M s G rp (glueCountM M (blockCountM M m) e) W,withCost_trace M s G rp r w W]

end ATG.PaperIVBalanced1085
