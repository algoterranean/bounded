import PaperIVMCVPLayerBridge1096
import PaperIVMCVPGateExtract1096
import PaperIVBalancedChartEval1095
namespace ATG.PaperIVMCVPAssembly1096
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1083
open ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPProjection1096 ATG.PaperIVMCVPLayerBridge1096 ATG.PaperIVMCVPGateExtract1096
set_option maxHeartbeats 2000000
def accAddr (M:Model)(g z x t:M.Num):M.Num := M.add (suc M (blockM M g z x)) (M.mul (nv M 3) t)
def PrevWire (M:Model)(g z x b:M.Num):Prop := (z=M.zero∧b=initM M x)∨∃ p,M.le p z∧suc M p=z∧b=finalM M g p x
def MaskedWire (M:Model)(E:M.Str)(g z x t b:M.Num)(mode:Bool):Prop :=
  (edgeBit M E z x t∧PrevWire M g z t b)∨(¬edgeBit M E z x t∧b=(if mode then M.zero else M.one))
structure LayerRows (M:Model)(r m g d:M.Num)(s:SEnv M)(E G I:M.Str):Prop where
  zeroRow : RowAt M r m s M.zero M.zero M.zero M.one false
  initialRows : ∀ x,strict M x g→
    (M.bit x I→RowAt M r m s (M.add M.one x) M.zero M.zero (initM M x) true)∧
    (¬M.bit x I→RowAt M r m s (M.add M.one x) M.zero M.zero (initM M x) false)
  startRows : ∀ z,strict M z d→∀ x,strict M x g→
    (M.bit (pairM M (suc M z) x) G→RowAt M r m s (blockM M g z x) M.zero M.zero (suc M (blockM M g z x)) true)∧
    (¬M.bit (pairM M (suc M z) x) G→RowAt M r m s (blockM M g z x) M.zero M.zero (suc M (blockM M g z x)) false)
  andRows : ∀ z,strict M z d→∀ x,strict M x g→M.bit (pairM M (suc M z) x) G→∀ t,strict M t g→
    let a:=accAddr M g z x t
    let b1:=suc M a
    let b2:=suc M b1
    ∃ b,MaskedWire M E g z x t b true∧
      RowAt M r m s a a b b1 true∧RowAt M r m s b1 b1 M.zero b2 true∧
      RowAt M r m s b2 b2 M.zero (accAddr M g z x (suc M t)) true
  orRows : ∀ z,strict M z d→∀ x,strict M x g→¬M.bit (pairM M (suc M z) x) G→∀ t,strict M t g→
    let a:=accAddr M g z x t
    let b1:=suc M a
    let b2:=suc M b1
    ∃ b,MaskedWire M E g z x t b false∧
      RowAt M r m s a a b b1 false∧RowAt M r m s b1 a b b2 true∧
      RowAt M r m s b2 b1 b2 (accAddr M g z x (suc M t)) false
theorem prev_wire_truth (M:Model)(HV:Satisfies M V0.Axiom)(W:M.Str)(g z x b:M.Num)
    (h:PrevWire M g z x b):M.bit b W↔ChartRead M W g z x :=by
  rcases h with ⟨hz,hb⟩|⟨p,_,hz,hb⟩
  · subst z b; exact (chart_read_initial M HV W g x).symm
  · subst z b; exact (chart_read_successor M HV W g p x).symm
theorem and_mask_truth (M:Model)(HV:Satisfies M V0.Axiom)(W E:M.Str)(g z x t b:M.Num)
    (hchart:M.bit M.zero W)(h:MaskedWire M E g z x t b true):
    M.bit b W↔(edgeBit M E z x t→ChartRead M W g z t) :=by
  rcases h with ⟨he,hp⟩|⟨hn,hb⟩
  · rw [prev_wire_truth M HV W g z t b hp]
    exact ⟨fun h _=>h,fun h=>h he⟩
  · change b=M.zero at hb
    subst b
    exact ⟨fun _ he=>False.elim (hn he),fun _=>hchart⟩
theorem or_mask_truth (M:Model)(HV:Satisfies M V0.Axiom)(W E:M.Str)(g z x t b:M.Num)
    (hzero:¬M.bit M.one W)(h:MaskedWire M E g z x t b false):
    M.bit b W↔(edgeBit M E z x t∧ChartRead M W g z t) :=by
  rcases h with ⟨he,hp⟩|⟨hn,hb⟩
  · rw [prev_wire_truth M HV W g z t b hp]
    exact ⟨fun h=>⟨he,h⟩,And.right⟩
  · change b=M.one at hb
    subst b
    exact ⟨fun h=>False.elim (hzero h),fun h=>False.elim (hn h.1)⟩
/-- Remaining emitter obligation is actual LayerRows. Every GateWitness for those rows supplies a literal MCVP history. -/
theorem layer_rows_to_mcvp (M:Model)(HV:Satisfies M V0.Axiom)(r m g d:M.Num)(s:SEnv M)(E G I W:M.Str)
    (hrows:LayerRows M r m g d s E G I)(hw:GateWitness M r m s W):
    ∃ Y,MCVPView M g d E G I Y :=by
  have hzero:¬M.bit M.one W:=row_chart_zero M r m s W hw M.zero M.one hrows.zeroRow
  apply full_chart_step_to_mcvp M HV g d E G I W
  · intro x hx
    obtain ⟨h1,h2⟩:=hrows.initialRows x hx
    by_cases he:M.bit x I
    · have hh:=row_chart_one M r m s W hw (M.add M.one x) (initM M x) (h1 he)
      simp [he,hh]
    · have hh:=row_chart_zero M r m s W hw (M.add M.one x) (initM M x) (h2 he)
      simp [he,hh]
  · intro z hz x hx
    obtain ⟨h1,h2⟩:=hrows.startRows z hz x hx
    rw [acc_initial M HV W g z x]
    by_cases he:M.bit (pairM M (suc M z) x) G
    · have hh:=row_chart_one M r m s W hw (blockM M g z x) (suc M (blockM M g z x)) (h1 he)
      simp [he,hh]
    · have hh:=row_chart_zero M r m s W hw (blockM M g z x) (suc M (blockM M g z x)) (h2 he)
      simp [he,hh]
  · intro z hz x hx hG t ht
    obtain ⟨b,hmask,h1,h2,h3⟩:=hrows.andRows z hz x hx hG t ht
    exact three_and_mask M r m s W hw _ _ _ _ _ _ _ _ h1 h2 h3 _ _
      (and_mask_truth M HV W E g z x t b hw.1.2.2 hmask)
  · intro z hz x hx hG t ht
    obtain ⟨b,hmask,h1,h2,h3⟩:=hrows.orRows z hz x hx hG t ht
    exact three_or_mask M r m s W hw _ _ _ _ _ _ _ _ h1 h2 h3 _ _
      (or_mask_truth M HV W E g z x t b hzero hmask)

open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1082 ATG.PaperIVBalanced1095

/-- Checked rank-to-MCVP readback conditional only on actual emitted rows and
    GateWF. Uniform existence of these rows is the next compiler obligation. -/
theorem layer_rank_to_mcvp (M:Model)(HV:Satisfies M V0.Axiom)
    (r m g d:M.Num)(s:SEnv M)(E G I:M.Str)
    (hrows:LayerRows M r m g d s E G I)(hWF:GateWF M r m s):
    ∃ D q O, Eval M (numEnv D q) (strEnv O O) sparseInput ∧
      (Holds M (numEnv D q) (fun _=>O) sparseRankOnly→∃ Y,MCVPView M g d E G I Y) :=by
  obtain ⟨D,q,O,hInput,hIff⟩:=chart_gate_rank M HV r m s hWF
  refine ⟨D,q,O,hInput,?_⟩
  intro hRank
  obtain ⟨W,hW⟩:=hIff.mp hRank
  exact layer_rows_to_mcvp M HV r m g d s E G I W hrows hW

#print axioms prev_wire_truth
#print axioms and_mask_truth
#print axioms or_mask_truth
#print axioms layer_rows_to_mcvp
#print axioms layer_rank_to_mcvp
end ATG.PaperIVMCVPAssembly1096
