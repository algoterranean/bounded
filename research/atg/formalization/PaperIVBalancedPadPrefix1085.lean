import PaperIVBalancedPadSelector1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P

def PrefixSelectorWF (M:Model)(r w:M.Num)(X:M.Str):Prop :=
  ∀ i,strict M i w→∃ v,M.le v r ∧ tableM M r i v X ∧
    ∀ v',M.le v' r→tableM M r i v' X→v'=v

def PrefixSelectorPad (M:Model)(r R w:M.Num)(X Y:M.Str):Prop :=
  ∀ i,strict M i w→∀ v,M.le v R→
    (tableM M R i v Y ↔ M.le v r ∧ tableM M r i v X)

theorem prefix_selector_pad_exists (M:Model)(HV:Satisfies M V0.Axiom)(r R w:M.Num)(X:M.Str):
    ∃ Y,PrefixSelectorPad M r R w X Y :=by
  let s:SEnv M:=fun _=>X
  obtain ⟨q,hq⟩:=pad_tables_exist M HV r w R w s
  refine ⟨q 0,?_⟩
  intro i hi v hv
  exact pad_old_cell M HV s q r w R w i v 0 hq hi hi hv (by decide)

theorem prefix_selector_pad_WF (M:Model)(HV:Satisfies M V0.Axiom)(r R w:M.Num)(X Y:M.Str)
    (hr:M.le r R)(hp:PrefixSelectorPad M r R w X Y)(h:PrefixSelectorWF M r w X):
    PrefixSelectorWF M R w Y :=by
  let s:SEnv M:=fun _=>X
  let F:=basic_facts M HV s
  intro i hi
  obtain ⟨v,hv,hs,hu⟩:=h i hi
  have hv':=le_trans F HV s _ _ _ hv hr
  refine ⟨v,hv',(hp i hi v hv').mpr ⟨hv,hs⟩,?_⟩
  intro v' hv' hs'
  obtain ⟨hb,hb'⟩:=(hp i hi v' hv').mp hs'
  exact hu v' hb hb'

theorem prefix_selector_pad_bit_iff (M:Model)(HV:Satisfies M V0.Axiom)(r R w:M.Num)
    (X Y W Z:M.Str)(hr:M.le r R)(hp:PrefixSelectorPad M r R w X Y)
    (hc:∀ v,M.le v r→(M.bit v Z ↔ M.bit v W))(i:M.Num)(hi:strict M i w):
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

/-- Actual two-circuit environment expected by the three-block compiler,
with N selector in slot 8 and cost selector in slot 9. -/
def sourceEnv {M:Model}(sN sC:SEnv M)(Nout Cout:M.Str):SEnv M :=
  fun j=>if j<4 then sN j else if j<8 then sC (j-4) else if j=8 then Nout else Cout

theorem sourceEnv_next {M:Model}(sN sC:SEnv M)(Nout Cout:M.Str):
    sourceEnv sN sC Nout Cout 8=Nout :=rfl
theorem sourceEnv_cost {M:Model}(sN sC:SEnv M)(Nout Cout:M.Str):
    sourceEnv sN sC Nout Cout 9=Cout :=rfl

theorem sourceEnv_gates (M:Model)(sN sC:SEnv M)(Nout Cout:M.Str)
    (r m:M.Num)(hN:GateWF M r m sN)(hC:GateWF M r m sC):
    ∀ g,M.le g (nv M 2)→GateWF M r m (which (sourceEnv sN sC Nout Cout) g) :=by
  intro g hg
  by_cases h:g=M.zero
  · subst g
    simpa only [GateWF,Triple,which,if_pos rfl,sourceEnv,show (0:Nat)<4 by decide,show (1:Nat)<4 by decide,
      show (2:Nat)<4 by decide,if_true] using hN
  · simpa only [GateWF,Triple,which,h,if_false,sourceEnv,show ¬(0+4:Nat)<4 by decide,
      show ¬(1+4:Nat)<4 by decide,show ¬(2+4:Nat)<4 by decide,
      show (0+4:Nat)<8 by decide,show (1+4:Nat)<8 by decide,show (2+4:Nat)<8 by decide,
      if_true,if_false,Nat.add_sub_cancel] using hC

theorem sourceEnv_next_WF (M:Model)(sN sC:SEnv M)(Nout Cout:M.Str)
    (r e:M.Num)(hn:SelectorWF M r e Nout):
    NextWF M r e (withNext (sourceEnv sN sC Nout Cout) (sourceEnv sN sC Nout Cout)) :=by
  simpa only [NextWF,withNext,if_true,sourceEnv_next] using hn

theorem common_padded_prefix_sources (M:Model)(HV:Satisfies M V0.Axiom)(sN sC:SEnv M)
    (rN rC mN mC e w:M.Num)(Nout Cout:M.Str)
    (hN:GateWF M rN mN sN)(hC:GateWF M rC mC sC)
    (hn:SelectorWF M rN e Nout)(hc:PrefixSelectorWF M rC w Cout):
    let R:=M.add rN rC; let L:=M.add mN mC
    ∃ qN qC Nout' Cout',
      PadEmit M rN mN R L sN qN ∧ PadEmit M rC mC R L sC qC ∧
      GateWF M R L qN ∧ GateWF M R L qC ∧
      SelectorPad M rN R e Nout Nout' ∧ PrefixSelectorPad M rC R w Cout Cout' ∧
      SelectorWF M R e Nout' ∧ PrefixSelectorWF M R w Cout' ∧
      (∀ g,M.le g (nv M 2)→GateWF M R L (which (sourceEnv qN qC Nout' Cout') g)) ∧
      NextWF M R e (withNext (sourceEnv qN qC Nout' Cout') (sourceEnv qN qC Nout' Cout')) :=by
  let R:=M.add rN rC
  let L:=M.add mN mC
  obtain ⟨hrN,hrC,hmN,hmC⟩:=common_dimensions M HV sN rN rC mN mC
  obtain ⟨qN,hqN,hqNW⟩:=pad_uniform_compiler M HV sN rN mN R L hrN hN
  obtain ⟨qC,hqC,hqCW⟩:=pad_uniform_compiler M HV sC rC mC R L hrC hC
  obtain ⟨Nout',hNo⟩:=selector_pad_exists M HV rN R e Nout
  obtain ⟨Cout',hCo⟩:=prefix_selector_pad_exists M HV rC R w Cout
  have hn':=selector_pad_WF M HV rN R e Nout Nout' hrN hNo hn
  have hc':=prefix_selector_pad_WF M HV rC R w Cout Cout' hrC hCo hc
  exact ⟨qN,qC,Nout',Cout',hqN,hqC,hqNW,hqCW,hNo,hCo,hn',hc',
    sourceEnv_gates M qN qC Nout' Cout' R L hqNW hqCW,
    sourceEnv_next_WF M qN qC Nout' Cout' R e hn'⟩

#print axioms prefix_selector_pad_bit_iff
#print axioms common_padded_prefix_sources
end
end ATG.PaperIVBalanced1085
