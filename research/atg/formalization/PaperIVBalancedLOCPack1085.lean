import PaperIVBalancedLOCDecode1085
import PaperIVBalancedLinkedPack1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 3000000

/-- Exact source certificate relation for original independently sized
next-state and cost circuit descriptors. -/
def OriginalLocalOpt (M:Model)(rN rC mN mC e w:M.Num)(sN sC:SEnv M)(Nout Cout:M.Str):Prop :=
  ∃ A B C,GateWitness M rN mN sN A ∧ GateWitness M rC mC sC B ∧ GateWitness M rC mC sC C ∧
    (∀ i,M.le i e→(M.bit i A↔M.bit i B)) ∧
    (∀ i,M.le i e→∀ v,M.le v rN→tableM M rN i v Nout→(M.bit v A↔M.bit i C)) ∧
    ¬OriginalCostLess M rC w Cout C B

/-- Convert the original optimum certificate to a literal packed three-block
valuation, with actual selected costs and no strict improvement. The
reserved last source coordinate gives the required pinned zero. -/
theorem pack_original_local_optimum (M:Model)(HV:Satisfies M V0.Axiom)
    (sN sC qN qC:SEnv M)(rN rC mN mC R L e w rp:M.Num)
    (Nout Cout Nout' Cout':M.Str)
    (hrN:strict M rN R)(hrC:M.le rC R)
    (heN:M.le e rN)(heC:M.le e rC)
    (hN:PadEmit M rN mN R L sN qN)(hC:PadEmit M rC mC R L sC qC)
    (hNo:SelectorPad M rN R e Nout Nout')
    (hCo:PrefixSelectorPad M rC R w Cout Cout')
    (hD:suc M rp=blockAreaM M R)
    (hopt:OriginalLocalOpt M rN rC mN mC e w sN sC Nout Cout):
    let s:=sourceEnv qN qC Nout' Cout'
    ∃ Z,BlockWitness M R L rp s Z ∧ Linked M R e (withNext s s) Z ∧
      ¬M.bit (blockWireM M R M.zero R) Z ∧ ¬SelectedLess M R w (withCost s s) Z :=by
  let s:=sourceEnv qN qC Nout' Cout'
  let F:=basic_facts M HV s
  obtain ⟨A,B,C,hA,hB,hC',hcur,hnext,hopt⟩:=hopt
  obtain ⟨Ap,hAp,hzero,hAeq⟩:=fresh_wire_false M HV sN qN rN mN R L hN hrN A hA
  obtain ⟨Bp,hBp,hBeq⟩:=pad_witness_extend_zero_spare M HV sC qC rC mC R L hC hrC B hB
  obtain ⟨Cp,hCp,hCeq⟩:=pad_witness_extend_zero_spare M HV sC qC rC mC R L hC hrC C hC'
  have hb (i:M.Num)(hi:M.le i rC):M.bit i Bp↔M.bit i B :=
    (hBeq i (le_trans F HV s _ _ _ hi hrC)).trans ⟨And.right,fun h=>⟨hi,h⟩⟩
  have hc (i:M.Num)(hi:M.le i rC):M.bit i Cp↔M.bit i C :=
    (hCeq i (le_trans F HV s _ _ _ hi hrC)).trans ⟨And.right,fun h=>⟨hi,h⟩⟩
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have hw0:which s M.zero=s:=by funext j; unfold which;rw [if_pos rfl]
  have hw1:which s M.one=(fun j=>s (j+4)):=by funext j; unfold which;rw [if_neg (Ne.symm h01)]
  have hw2:which s (nv M 2)=(fun j=>s (j+4)):=by funext j; unfold which;rw [if_neg h20]
  have h1:GateWitness M R L (which s M.zero) Ap:=by
    rw [hw0]
    simpa [s,sourceEnv,GateWitness,GateSem,Triple] using hAp
  have h2:GateWitness M R L (which s M.one) Bp:=by
    rw [hw1]
    simpa [s,sourceEnv,GateWitness,GateSem,Triple] using hBp
  have h3:GateWitness M R L (which s (nv M 2)) Cp:=by
    rw [hw2]
    simpa [s,sourceEnv,GateWitness,GateSem,Triple] using hCp
  have hcur' (i:M.Num)(hi:M.le i e):M.bit i Ap↔M.bit i Bp :=
    (hAeq i (le_trans F HV s _ _ _ hi heN)).trans ((hcur i hi).trans (hb i (le_trans F HV s _ _ _ hi heC)).symm)
  have hnext' (i:M.Num)(hi:M.le i e)(v:M.Num)(hv:M.le v R)
      (hs:tableM M R i v ((withNext s s) 4)):M.bit v Ap↔M.bit i Cp :=by
    obtain ⟨hv',hs'⟩:=(hNo i hi v hv).mp hs
    exact (hAeq v hv').trans ((hnext i hi v hv' hs').trans (hc i (le_trans F HV s _ _ _ hi heC)).symm)
  have he:=le_trans F HV s _ _ _ heN hrN.1
  obtain ⟨Z,hZ,hLinks,hz0,haz,hbz,hcz⟩:=
    pack_linked_blocks M HV s R L rp e R he (le_refl F _) hD Ap Bp Cp h1 h2 h3 hcur' hnext' hzero
  have hBit (g:M.Num)(W:M.Str)(hk:∀ v,M.le v R→(M.bit (blockWireM M R g v) Z↔M.bit v W))
      (i:M.Num): costAt M R i g (withCost s s) Z↔SelectedBit M R i Cout' W:=by
    unfold costAt SelectedBit
    change (∃ v,M.le v R ∧ tableM M R i v Cout' ∧ M.bit (blockWireM M R g v) Z) ↔ _
    constructor
    · rintro ⟨v,hv,hs,hw⟩
      exact ⟨v,hv,hs,(hk v hv).mp hw⟩
    · rintro ⟨v,hv,hs,hw⟩
      exact ⟨v,hv,hs,(hk v hv).mpr hw⟩
  have hA' (i:M.Num)(hi:strict M i w):SelectedBit M rC i Cout C↔costAt M R i (nv M 2) (withCost s s) Z :=
    ((prefix_selector_pad_bit_iff M HV rC R w Cout Cout' C Cp hrC hCo hc i hi).symm).trans (hBit (nv M 2) Cp hcz i).symm
  have hB' (i:M.Num)(hi:strict M i w):SelectedBit M rC i Cout B↔costAt M R i M.one (withCost s s) Z :=
    ((prefix_selector_pad_bit_iff M HV rC R w Cout Cout' B Bp hrC hCo hb i hi).symm).trans (hBit M.one Bp hbz i).symm
  exact ⟨Z,hZ,hLinks,hz0,fun h=>hopt ((original_cost_less_congr M rC R w Cout C B (withCost s s) Z hA' hB').mpr h)⟩

#print axioms pack_original_local_optimum
end ATG.PaperIVBalanced1085
