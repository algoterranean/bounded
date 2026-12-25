import PaperIVBalancedSpare1085
import PaperIVBalancedBlockExtract1084

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- Project the three actual packed valuations. The input chart bit of
N is one by global VLayout; the input links give that bit to C-current;
and selecting N's constant chart wire as zero-th output gives it to C-next. -/
theorem project_linked_blocks (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)
    (r m rp e:M.Num)(he:M.le e r)
    (hChart:tableM M r M.zero M.zero ((withNext s s) 4))
    (W:M.Str)(hB:BlockWitness M r m rp s W)(hL:Linked M r e (withNext s s) W):
    ∃ A B C,GateWitness M r m (which s M.zero) A ∧
      GateWitness M r m (which s M.one) B ∧ GateWitness M r m (which s (nv M 2)) C ∧
      (∀ i,M.le i r→(M.bit i A ↔ M.bit (blockWireM M r M.zero i) W)) ∧
      (∀ i,M.le i r→(M.bit i B ↔ M.bit (blockWireM M r M.one i) W)) ∧
      (∀ i,M.le i r→(M.bit i C ↔ M.bit (blockWireM M r (nv M 2) i) W)) ∧
      (∀ i,M.le i e→(M.bit i A ↔ M.bit i B)) ∧
      (∀ i,M.le i e→∀ v,M.le v r→tableM M r i v ((withNext s s) 4)→
          (M.bit v A ↔ M.bit i C)) :=by
  let F:=basic_facts M HV s
  have hzA:M.bit (blockWireM M r M.zero M.zero) W:=by
    unfold blockWireM blockPosM
    rw [zero_mul F HV s,F.B3]
    exact hB.1.2.2
  have hzB: M.bit (blockWireM M r M.one M.zero) W:=(hL.1 M.zero (F.B9 _)).mp hzA
  have hzC:M.bit (blockWireM M r (nv M 2) M.zero) W:=
    (hL.2 M.zero (F.B9 _) M.zero (F.B9 _) hChart).mp hzA
  obtain ⟨A,hA,ha⟩:=block_extract_gate_witness M HV r m rp M.zero s W (F.B9 _) hB hzA
  obtain ⟨B,hB',hb⟩:=block_extract_gate_witness M HV r m rp M.one s W (slot_one_le_two M HV s) hB hzB
  obtain ⟨C,hC,hc⟩:=block_extract_gate_witness M HV r m rp (nv M 2) s W (le_refl F _) hB hzC
  refine ⟨A,B,C,hA,hB',hC,ha,hb,hc,?_,?_⟩
  · intro i hi
    have hir:=le_trans F HV s _ _ _ hi he
    exact (ha i hir).trans ((hL.1 i hi).trans (hb i hir).symm)
  · intro i hi v hv hsel
    have hir:=le_trans F HV s _ _ _ hi he
    exact (ha v hv).trans ((hL.2 i hi v hv hsel).trans (hc i hir).symm)

/-- For common padded circuits, actual block projection followed by
marker-safe unpadding yields true source valuations, with the same
selected output bits and same input bits. -/
theorem project_common_original (M:Model)(HV:Satisfies M V0.Axiom)
    (sN sC qN qC:SEnv M)(rN rC mN mC R L e w rp:M.Num)
    (Nout Cout Nout' Cout':M.Str)
    (hrN:M.le rN R)(hrC:M.le rC R)(hmN:M.le mN L)(hmC:M.le mC L)
    (heN:M.le e rN)(heC:M.le e rC)
    (hN:PadEmit M rN mN R L sN qN)(hC:PadEmit M rC mC R L sC qC)
    (hNo:SelectorPad M rN R e Nout Nout')
    (hCo:PrefixSelectorPad M rC R w Cout Cout')
    (hChart:tableM M rN M.zero M.zero Nout)
    (W:M.Str)
    (hb:BlockWitness M R L rp (sourceEnv qN qC Nout' Cout') W)
    (hl:Linked M R e (withNext (sourceEnv qN qC Nout' Cout') (sourceEnv qN qC Nout' Cout')) W):
    ∃ A B C,GateWitness M rN mN sN A ∧ GateWitness M rC mC sC B ∧ GateWitness M rC mC sC C ∧
      (∀ i,M.le i e→(M.bit i A ↔ M.bit i B)) ∧
      (∀ i,M.le i e→∀ v,M.le v rN→tableM M rN i v Nout→(M.bit v A ↔ M.bit i C)) ∧
      (∀ i,strict M i w→(SelectedBit M rC i Cout B ↔ ∃ v,M.le v R ∧ tableM M R i v Cout' ∧ M.bit (blockWireM M R M.one v) W)) ∧
      (∀ i,strict M i w→(SelectedBit M rC i Cout C ↔ ∃ v,M.le v R ∧ tableM M R i v Cout' ∧ M.bit (blockWireM M R (nv M 2) v) W)) :=by
  let s:=sourceEnv qN qC Nout' Cout'
  let F:=basic_facts M HV s
  have hChart':tableM M R M.zero M.zero Nout':=
    (hNo _ (F.B9 _) _ (F.B9 _)).mpr ⟨F.B9 _,hChart⟩
  have hChart'':tableM M R M.zero M.zero ((withNext s s) 4):=hChart'
  obtain ⟨Ap,Bp,Cp,hAp,hBp,hCp,ha,hb',hc,hcur,hnext⟩:=
    project_linked_blocks M HV s R L rp e (le_trans F HV s _ _ _ heN hrN) hChart'' W hb hl
  have h01:=slot_zero_ne_one M HV s
  have h20:=slot_two_ne_zero M HV s
  have hw0:which s M.zero=s:=by funext j; unfold which; rw [if_pos rfl]
  have hw1:which s M.one=(fun j=>s (j+4)):=by funext j; unfold which;rw [if_neg (Ne.symm h01)]
  have hw2:which s (nv M 2)=(fun j=>s (j+4)):=by funext j; unfold which;rw [if_neg h20]
  rw [hw0] at hAp
  rw [hw1] at hBp
  rw [hw2] at hCp
  have hA':GateWitness M R L qN Ap:=by
    simpa [s,sourceEnv,GateWitness,GateSem,Triple] using hAp
  have hB':GateWitness M R L qC Bp:=by
    simpa [s,sourceEnv,GateWitness,GateSem,Triple] using hBp
  have hC':GateWitness M R L qC Cp:=by
    simpa [s,sourceEnv,GateWitness,GateSem,Triple] using hCp
  obtain ⟨A,hA,hAeq⟩:=pad_witness_project M HV sN qN rN mN R L hN hrN hmN Ap hA'
  obtain ⟨B,hB,hBeq⟩:=pad_witness_project M HV sC qC rC mC R L hC hrC hmC Bp hB'
  obtain ⟨C,hC',hCeq⟩:=pad_witness_project M HV sC qC rC mC R L hC hrC hmC Cp hC'
  refine ⟨A,B,C,hA,hB,hC',?_,?_,?_,?_⟩
  · intro i hi
    exact (hAeq i (le_trans F HV s _ _ _ hi heN)).symm.trans
      ((hcur i hi).trans (hBeq i (le_trans F HV s _ _ _ hi heC)))
  · intro i hi v hv hsel
    have hv':=le_trans F HV s _ _ _ hv hrN
    have hs':tableM M R i v ((withNext s s) 4):=(hNo i hi v hv').mpr ⟨hv,hsel⟩
    exact (hAeq v hv).symm.trans
      ((hnext i hi v hv' hs').trans (hCeq i (le_trans F HV s _ _ _ hi heC)))
  · intro i hi
    rw [←prefix_selector_pad_bit_iff M HV rC R w Cout Cout' B Bp hrC hCo hBeq i hi]
    unfold SelectedBit
    constructor
    · rintro ⟨v,hv,hs,hbit⟩
      exact ⟨v,hv,hs,(hb' v hv).mp hbit⟩
    · rintro ⟨v,hv,hs,hbit⟩
      exact ⟨v,hv,hs,(hb' v hv).mpr hbit⟩
  · intro i hi
    rw [←prefix_selector_pad_bit_iff M HV rC R w Cout Cout' C Cp hrC hCo hCeq i hi]
    unfold SelectedBit
    constructor
    · rintro ⟨v,hv,hs,hbit⟩
      exact ⟨v,hv,hs,(hc v hv).mp hbit⟩
    · rintro ⟨v,hv,hs,hbit⟩
      exact ⟨v,hv,hs,(hc v hv).mpr hbit⟩

#print axioms project_linked_blocks
#print axioms project_common_original
end ATG.PaperIVBalanced1085
