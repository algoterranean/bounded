import PaperIVBalancedBlockSem1084

/-! Exact internal N,C,C∘N relational circuit composition with
literal wires and actual one-hot N output selector as source. The
comparator is a separate source normalization task. -/
namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

def withNext {M:Model} (s q:SEnv M):SEnv M := fun j=>if j=4 then s 8 else q j

def ComposedWitness (M:Model) (r m e rp z t:M.Num) (s:SEnv M) (W:M.Str) : Prop :=
  BlockWitness M r m rp s W ∧ Linked M r e (withNext s s) W ∧ ¬M.bit z W ∧ M.bit t W

theorem withNext_index (M:Model) (s q:SEnv M) (r e:M.Num) :
    NextWF M r e (withNext s q) ↔ NextWF M r e (withNext s s) := by
  unfold NextWF withNext
  simp

theorem withNext_WF (M:Model) (s q:SEnv M) (rp m:M.Num) :
    GateWF M rp m (withNext s q) ↔ GateWF M rp m q := by
  unfold GateWF Triple withNext
  simp

theorem withNext_witness (M:Model) (s q:SEnv M) (rp m:M.Num) (W:M.Str) :
    GateWitness M rp m (withNext s q) W ↔ GateWitness M rp m q W := by
  unfold GateWitness Triple GateSem withNext
  simp

theorem withNext_linked (M:Model) (s q:SEnv M) (r e:M.Num) (W:M.Str) :
    Linked M r e (withNext s q) W ↔ Linked M r e (withNext s s) W := by
  unfold Linked withNext
  simp

theorem internal_compose_pinned_sparse (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (r m e z t:M.Num) (he:M.le e r)
    (hWF:∀ g,M.le g (nv M 2)→GateWF M r m (which s g))
    (hNext:NextWF M r e (withNext s s))
    (hz:strict M z (blockAreaM M r)) (ht:strict M t (blockAreaM M r)) :
    ∃ rp q Q V I R O,suc M rp=blockAreaM M r ∧
      BlockEmit M r m s q ∧ GlueEmit M rp r (blockCountM M m) e z (withNext s q) Q ∧
      PinnedSource M rp (glueCountM M (blockCountM M m) e) z t Q V ∧
      GateWord M rp (pinRows M (glueCountM M (blockCountM M m) e)) V I ∧
      suc M R=rectAreaM M rp (pinRows M (glueCountM M (blockCountM M m) e)) ∧
      EmittedWord M rp (pinRows M (glueCountM M (blockCountM M m) e)) I O ∧
      Eval M (numEnv R (outRowsM M rp (pinRows M (glueCountM M (blockCountM M m) e)))) (strEnv O O) sparseInput ∧
      (Holds M (numEnv R (outRowsM M rp (pinRows M (glueCountM M (blockCountM M m) e)))) (fun _=>O) sparseRankOnly ↔
        ∃ W,ComposedWitness M r m e rp z t s W) := by
  let F:=basic_facts M HV s
  obtain ⟨rp,q,hD,hB,hW⟩:=uniform_three_block_compiler M HV s r m hWF
  rw [←hD] at hz ht
  have hz':M.le z rp:=(F.B11 _ _).mpr hz
  have ht':M.le t rp:=(F.B11 _ _).mpr ht
  have hN:NextWF M r e (withNext s q):=(withNext_index M s q r e).mpr hNext
  obtain ⟨Q,hQ,hQW⟩:=glue_uniform_compiler M HV (withNext s q) rp r (blockCountM M m) e z
    hD he hz' ((withNext_WF M s q rp (blockCountM M m)).mpr hW) hN
  obtain ⟨V,I,R,O,hV,hI,hR,hO,hS,hEq⟩:=pinned_sparse_reduction M HV rp (glueCountM M (blockCountM M m) e)
    z t Q hz' ht' hQW
  refine ⟨rp,q,Q,V,I,R,O,hD,hB,hQ,hV,hI,hR,hO,hS,hEq.trans ?_⟩
  apply exists_congr
  intro W
  constructor
  · rintro ⟨hGW,hz0,ht0⟩
    obtain ⟨hG,hl⟩:=(glue_witness_iff M HV (withNext s q) Q rp r (blockCountM M m) e z
      hD hQ he hz' hN W hz0).mp hGW
    exact ⟨(block_witness_iff M HV s q r m rp hD hB W).mp ((withNext_witness M s q rp (blockCountM M m) W).mp hG),
      (withNext_linked M s q r e W).mp hl,hz0,ht0⟩
  · rintro ⟨hB',hL,hz0,ht0⟩
    have hG:GateWitness M rp (blockCountM M m) (withNext s q) W :=
      (withNext_witness M s q rp (blockCountM M m) W).mpr ((block_witness_iff M HV s q r m rp hD hB W).mpr hB')
    exact ⟨(glue_witness_iff M HV (withNext s q) Q rp r (blockCountM M m) e z hD hQ he hz' hN W hz0).mpr
      ⟨hG,(withNext_linked M s q r e W).mpr hL⟩,hz0,ht0⟩

end ATG.PaperIVBalanced1084
