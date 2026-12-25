import PaperIVBalancedPadWitness1085
namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

def SelectorWF (M:Model)(r e:M.Num)(X:M.Str):Prop :=
  ∀ i,M.le i e→∃ v,M.le v r ∧ tableM M r i v X ∧
    ∀ v',M.le v' r→tableM M r i v' X→v'=v

def SelectorPad (M:Model)(r R e:M.Num)(X Y:M.Str):Prop :=
  ∀ i,M.le i e→∀ v,M.le v R→
    (tableM M R i v Y ↔ M.le v r ∧ tableM M r i v X)

theorem selector_pad_exists (M:Model)(HV:Satisfies M V0.Axiom)(r R e:M.Num)(X:M.Str):
    ∃ Y,SelectorPad M r R e X Y :=by
  let s:SEnv M:=fun _=>X
  let F:=basic_facts M HV s
  obtain ⟨q,hq⟩:=pad_tables_exist M HV r (suc M e) R (suc M e) s
  refine ⟨q 0,?_⟩
  intro i hi v hv
  have hi':strict M i (suc M e):=(F.B11 _ _).mp hi
  exact pad_old_cell M HV s q r (suc M e) R (suc M e) i v 0 hq hi' hi' hv (by decide)

theorem selector_pad_WF (M:Model)(HV:Satisfies M V0.Axiom)(r R e:M.Num)(X Y:M.Str)
    (hr:M.le r R)(hp:SelectorPad M r R e X Y)(h:SelectorWF M r e X):
    SelectorWF M R e Y :=by
  let s:SEnv M:=fun _=>X
  let F:=basic_facts M HV s
  intro i hi
  obtain ⟨v,hv,hs,hu⟩:=h i hi
  have hv':=le_trans F HV s _ _ _ hv hr
  refine ⟨v,hv',(hp i hi v hv').mpr ⟨hv,hs⟩,?_⟩
  intro v' hv' hs'
  obtain ⟨hb,hb'⟩:=(hp i hi v' hv').mp hs'
  exact hu v' hb hb'

def SelectedBit (M:Model)(r i:M.Num)(X W:M.Str):Prop :=
  ∃ v,M.le v r ∧ tableM M r i v X ∧ M.bit v W

theorem selector_pad_bit_iff (M:Model)(HV:Satisfies M V0.Axiom)(r R e:M.Num)
    (X Y W Z:M.Str)(hr:M.le r R)(hp:SelectorPad M r R e X Y)
    (hc:∀ v,M.le v r→(M.bit v Z ↔ M.bit v W))(i:M.Num)(hi:M.le i e):
    SelectedBit M R i Y Z ↔ SelectedBit M r i X W :=by
  let s:SEnv M:=fun _=>X
  let F:=basic_facts M HV s
  constructor
  · rintro ⟨v,hv,hsel,hbit⟩
    obtain ⟨hv',hsel'⟩:=(hp i hi v hv).mp hsel
    exact ⟨v,hv',hsel',(hc v hv').mp hbit⟩
  · rintro ⟨v,hv,hsel,hbit⟩
    have hv':=le_trans F HV s _ _ _ hv hr
    exact ⟨v,hv',(hp i hi v hv').mpr ⟨hv,hsel⟩,(hc v hv).mpr hbit⟩

theorem common_dimensions (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)
    (rN rC mN mC:M.Num):
    let R:=M.add rN rC; let L:=M.add mN mC
    M.le rN R ∧ M.le rC R ∧ M.le mN L ∧ M.le mC L :=by
  let F:=basic_facts M HV s
  refine ⟨F.B8 _ _,?_,F.B8 _ _,?_⟩
  · rw [add_comm F HV s]; exact F.B8 _ _
  · rw [add_comm F HV s]; exact F.B8 _ _

/-- Simultaneous common-size padding of actual separate source circuits.
The next and cost selectors use the new row stride, with exact old wire
support. Witness projections preserve every original coordinate. -/
theorem common_padded_sources (M:Model)(HV:Satisfies M V0.Axiom)(sN sC:SEnv M)
    (rN rC mN mC e w:M.Num)(Nout Cout:M.Str)
    (hN:GateWF M rN mN sN)(hC:GateWF M rC mC sC)
    (hn:SelectorWF M rN e Nout)(hc:SelectorWF M rC w Cout):
    let R:=M.add rN rC; let L:=M.add mN mC
    ∃ qN qC Nout' Cout',
      PadEmit M rN mN R L sN qN ∧ PadEmit M rC mC R L sC qC ∧
      GateWF M R L qN ∧ GateWF M R L qC ∧
      SelectorPad M rN R e Nout Nout' ∧ SelectorPad M rC R w Cout Cout' ∧
      SelectorWF M R e Nout' ∧ SelectorWF M R w Cout' ∧
      ((∃ Z,GateWitness M R L qN Z)↔∃ W,GateWitness M rN mN sN W) ∧
      ((∃ Z,GateWitness M R L qC Z)↔∃ W,GateWitness M rC mC sC W) :=by
  let R:=M.add rN rC
  let L:=M.add mN mC
  obtain ⟨hrN,hrC,hmN,hmC⟩:=common_dimensions M HV sN rN rC mN mC
  obtain ⟨qN,hqN,hqNW⟩:=pad_uniform_compiler M HV sN rN mN R L hrN hN
  obtain ⟨qC,hqC,hqCW⟩:=pad_uniform_compiler M HV sC rC mC R L hrC hC
  obtain ⟨Nout',hNo⟩:=selector_pad_exists M HV rN R e Nout
  obtain ⟨Cout',hCo⟩:=selector_pad_exists M HV rC R w Cout
  exact ⟨qN,qC,Nout',Cout',hqN,hqC,hqNW,hqCW,hNo,hCo,
    selector_pad_WF M HV rN R e Nout Nout' hrN hNo hn,
    selector_pad_WF M HV rC R w Cout Cout' hrC hCo hc,
    pad_gate_witness_iff M HV sN qN rN mN R L hqN hrN hmN,
    pad_gate_witness_iff M HV sC qC rC mC R L hqC hrC hmC⟩

#print axioms selector_pad_exists
#print axioms selector_pad_bit_iff
#print axioms common_padded_sources
end ATG.PaperIVBalanced1085
