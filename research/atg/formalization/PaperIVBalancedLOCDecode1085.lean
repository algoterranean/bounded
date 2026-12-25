import PaperIVBalancedProjectLOC1085
import PaperIVBalancedLOCCompiler1085
import PaperIVBalancedCmpOptimal1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 3000000

def OriginalCostLess (M:Model)(r w:M.Num)(Cout A B:M.Str):Prop :=
  ∃ j,strict M j w ∧ ¬SelectedBit M r j Cout A ∧ SelectedBit M r j Cout B ∧
    ∀ k,strict M k w→strict M j k→(SelectedBit M r k Cout A↔SelectedBit M r k Cout B)

theorem original_cost_less_congr (M:Model)(r R w:M.Num)(Cout A B:M.Str)(s:SEnv M)(W:M.Str)
    (ha:∀ i,strict M i w→(SelectedBit M r i Cout A↔costAt M R i (nv M 2) s W))
    (hb:∀ i,strict M i w→(SelectedBit M r i Cout B↔costAt M R i M.one s W)):
    OriginalCostLess M r w Cout A B ↔ SelectedLess M R w s W :=by
  constructor
  · rintro ⟨j,hj,h1,h2,h3⟩
    refine ⟨j,hj,fun h=>h1 ((ha j hj).mpr h),(hb j hj).mp h2,?_⟩
    intro k hk hkj
    exact (ha k hk).symm.trans ((h3 k hk hkj).trans (hb k hk))
  · rintro ⟨j,hj,h1,h2,h3⟩
    refine ⟨j,hj,fun h=>h1 ((ha j hj).mp h),(hb j hj).mpr h2,?_⟩
    intro k hk hkj
    exact (ha k hk).trans ((h3 k hk hkj).trans (hb k hk).symm)

/-- Project the enlarged comparator rectangle onto all old live wires;
the old marker is explicitly replaced. -/
theorem comparator_project_old (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)
    (rp m w:M.Num)(W:M.Str)(hl:VLayout M (cmpMaxM M rp w) W)
    (ho:CmpOldChecks M rp m s W):
    ∃ Z,GateWitness M rp m s Z ∧ ∀ a,M.le a rp→(M.bit a Z↔M.bit a W) :=by
  obtain ⟨Z,hZ,hbits⟩:=resize_vector M HV (cmpMaxM M rp w) rp W hl.2.2
  have hb (a:M.Num)(ha:M.le a rp):M.bit a Z↔M.bit a W :=
    hbits a (cmp_old_coord M HV s rp w a ha) ha
  refine ⟨Z,⟨hZ,?_⟩,hb⟩
  intro k hk a b c ha hb' hc ht
  unfold GateSem
  rw [hb a ha,hb b hb',hb c hc]
  exact ho k hk a b c ha hb' hc ht

/-- Actual original-source local-optimum certificate extracted from the
accepted polynomial-size comparator and circuit-glue witness. No assumption
about ability to evaluate either circuit or generate its witness in V0. -/
theorem decoded_original_local_optimum (M:Model)(HV:Satisfies M V0.Axiom)
    (sN sC qN qC:SEnv M)(rN rC mN mC R L e w rp z:M.Num)
    (Nout Cout Nout' Cout':M.Str)
    (hrN:M.le rN R)(hrC:M.le rC R)(hmN:M.le mN L)(hmC:M.le mC L)
    (heN:M.le e rN)(heC:M.le e rC)
    (hN:PadEmit M rN mN R L sN qN)(hC:PadEmit M rC mC R L sC qC)
    (hNo:SelectorPad M rN R e Nout Nout')
    (hCo:PrefixSelectorPad M rC R w Cout Cout')
    (hChart:tableM M rN M.zero M.zero Nout)
    (hD:suc M rp=blockAreaM M R)(hz:M.le z rp)
    (hNext:NextWF M R e (withNext (sourceEnv qN qC Nout' Cout') (sourceEnv qN qC Nout' Cout')))
    (hCost:CostWF M R w (withCost (sourceEnv qN qC Nout' Cout') (sourceEnv qN qC Nout' Cout')))
    (B G:SEnv M)
    (hB:BlockEmit M R L (sourceEnv qN qC Nout' Cout') B)
    (hG:GlueEmit M rp R (blockCountM M L) e z (withNext (sourceEnv qN qC Nout' Cout') B) G)
    (W:M.Str)
    (hW:VLayout M (cmpMaxM M rp w) W)
    (hOld:CmpOldChecks M rp (glueCountM M (blockCountM M L) e) G W)
    (hTrace:CmpTrace M rp R w (withCost (sourceEnv qN qC Nout' Cout') (sourceEnv qN qC Nout' Cout')) W)
    (hzero:¬M.bit z W):
    ∃ A B C,GateWitness M rN mN sN A ∧ GateWitness M rC mC sC B ∧ GateWitness M rC mC sC C ∧
      (∀ i,M.le i e→(M.bit i A↔M.bit i B)) ∧
      (∀ i,M.le i e→∀ v,M.le v rN→tableM M rN i v Nout→(M.bit v A↔M.bit i C)) ∧
      ¬OriginalCostLess M rC w Cout C B :=by
  let s:=sourceEnv qN qC Nout' Cout'
  let F:=basic_facts M HV s
  obtain ⟨Z,hZ,hcopy⟩:=comparator_project_old M HV G rp (glueCountM M (blockCountM M L) e) w W hW hOld
  have hz0:¬M.bit z Z:=fun h=>hzero ((hcopy z hz).mp h)
  have hn:NextWF M R e (withNext s B):=(withNext_index M s B R e).mpr hNext
  have he:=le_trans F HV s _ _ _ heN hrN
  obtain ⟨hGates,hLinks⟩:=(glue_witness_iff M HV (withNext s B) G rp R (blockCountM M L) e z hD hG he hz hn Z hz0).mp hZ
  have hBlocks:BlockWitness M R L rp s Z:=
    (block_witness_iff M HV s B R L rp hD hB Z).mp ((withNext_witness M s B rp (blockCountM M L) Z).mp hGates)
  have hLinked:Linked M R e (withNext s s) Z:=(withNext_linked M s B R e Z).mp hLinks
  obtain ⟨A,B',C,hA,hB',hC',hcur,hnext,hbc,hcc⟩:=
    project_common_original M HV sN sC qN qC rN rC mN mC R L e w rp Nout Cout Nout' Cout'
      hrN hrC hmN hmC heN heC hN hC hNo hCo hChart Z hBlocks hLinked
  have hp (g v:M.Num)(hg:M.le g (nv M 2))(hv:M.le v R):M.le (blockWireM M R g v) rp:=by
    have hh:=block_wire_bound M HV s R g v hg hv
    rw [←hD] at hh
    exact (F.B11 _ _).mpr hh
  have hBit (i g:M.Num)(hg:M.le g (nv M 2)):
      (∃ v,M.le v R ∧ tableM M R i v Cout' ∧ M.bit (blockWireM M R g v) Z) ↔
        costAt M R i g (withCost s s) W :=by
    unfold costAt
    change (∃ v,M.le v R ∧ tableM M R i v Cout' ∧ M.bit (blockWireM M R g v) Z) ↔
      (∃ v,M.le v R ∧ tableM M R i v Cout' ∧ M.bit (blockWireM M R g v) W)
    constructor
    · rintro ⟨v,hv,hs,hbit⟩
      exact ⟨v,hv,hs,(hcopy _ (hp g v hg hv)).mp hbit⟩
    · rintro ⟨v,hv,hs,hbit⟩
      exact ⟨v,hv,hs,(hcopy _ (hp g v hg hv)).mpr hbit⟩
  have ha (i:M.Num)(hi:strict M i w):SelectedBit M rC i Cout C↔costAt M R i (nv M 2) (withCost s s) W :=
    (hcc i hi).trans (hBit i (nv M 2) (le_refl F _))
  have hb (i:M.Num)(hi:strict M i w):SelectedBit M rC i Cout B'↔costAt M R i M.one (withCost s s) W :=
    (hbc i hi).trans (hBit i M.one (slot_one_le_two M HV s))
  exact ⟨A,B',C,hA,hB',hC',hcur,hnext,
    fun h=>cmp_trace_selected_nonimproving M HV rp R w (withCost s s) W hCost hTrace
      ((original_cost_less_congr M rC R w Cout C B' (withCost s s) W ha hb).mp h)⟩

#print axioms comparator_project_old
#print axioms decoded_original_local_optimum
end ATG.PaperIVBalanced1085
