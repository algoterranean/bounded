import PaperIVBalancedPadPrefix1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- Stronger selected copy, including zero initialization of genuinely
fresh padding coordinates. No source marker is copied into a live wire. -/
theorem resize_vector_exact (M:Model)(HV:Satisfies M V0.Axiom)(r R:M.Num)(W:M.Str)
    (hz:M.bit M.zero W):
    ∃ Z,VLayout M R Z ∧ ∀ i,M.le i R→(M.bit i Z ↔ M.le i r ∧ M.bit i W) :=by
  let s:SEnv M:=fun _=>W
  let n:NEnv M:=fun j=>if j=0 then r else R
  let F:=basic_facts M HV s
  let b:=suc M (suc M R)
  obtain ⟨Z,hZ,h⟩:=comprehension_of_satisfies M HV
    ((resizeBit (free 0) (free 1) (free 2)) 0) n s b
  have hh (u:M.Num)(hu:strict M u b):
      M.bit u Z ↔ u=suc M R ∨ M.le u r ∧ M.le u R ∧ M.bit u W :=by
    simpa [resizeBit,dim,free,eq,le,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,one,succ,Eval,evalTerm,push,evalNatTerm_generic,suc,n,s,b,strict] using h u hu
  have hm:M.bit (suc M R) Z:=
    (hh _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hb (i:M.Num)(hI:M.le i R):M.bit i Z ↔ M.le i r ∧ M.bit i W :=by
    have hs:strict M i (suc M R):=(F.B11 _ _).mp hI
    rw [hh _ (strict_le_trans F HV s _ _ _ hs (le_suc F _ _ (le_refl F _)))]
    exact ⟨fun h=>⟨(h.resolve_left hs.2).1,(h.resolve_left hs.2).2.2⟩,
      fun h=>Or.inr ⟨h.1,hI,h.2⟩⟩
  exact ⟨Z,⟨hZ,hm,(hb _ (F.B9 _)).mpr ⟨F.B9 _,hz⟩⟩,hb⟩

theorem pad_witness_extend_zero_spare (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L:M.Num)(he:PadEmit M r m R L s q)
    (hr:M.le r R)(W:M.Str)(hw:GateWitness M r m s W):
    ∃ Z,GateWitness M R L q Z ∧ ∀ i,M.le i R→(M.bit i Z ↔ M.le i r ∧ M.bit i W) :=by
  let F:=basic_facts M HV s
  obtain ⟨Z,hZ,hbits⟩:=resize_vector_exact M HV r R W hw.1.2.2
  have hcopy (i:M.Num)(hi:M.le i r):M.bit i Z ↔ M.bit i W :=
    (hbits i (le_trans F HV s _ _ _ hi hr)).trans ⟨And.right,fun h=>⟨hi,h⟩⟩
  refine ⟨Z,⟨hZ,?_⟩,hbits⟩
  intro k hk a b c ha hb hc ht
  by_cases ho:strict M k m
  · obtain ⟨h1,h2,h3,h4⟩:=(pad_old_triple M HV s q r m R L k a b c he hk ho ha hb hc).mp ht
    exact (pad_gate_sem_preserved M HV s q r m R L k a b c he hk ho W Z
      (hcopy _ h1) (hcopy _ h2) (hcopy _ h3)).mpr (hw.2 k ho a b c h1 h2 h3 h4)
  · have hn:M.le m k:=by
      rcases F.B10 k m with hl|hl
      · by_cases h:k=m
        · rw [h]; exact le_refl F _
        · exact False.elim (ho ⟨hl,h⟩)
      · exact hl
    obtain ⟨rfl,rfl,rfl⟩:=(pad_new_triple M HV s q r m R L k a b c he hk hn ha hb hc).mp ht
    unfold GateSem
    simp [pad_new_tag M s q r m R L k he hk hn]

theorem common_dimensions_spare (M:Model)(HV:Satisfies M V0.Axiom)(s:SEnv M)
    (rN rC mN mC:M.Num):
    let R:=suc M (M.add rN rC); let L:=M.add mN mC
    strict M rN R ∧ strict M rC R ∧ M.le mN L ∧ M.le mC L :=by
  let F:=basic_facts M HV s
  obtain ⟨hN,hC,hmN,hmC⟩:=common_dimensions M HV s rN rC mN mC
  exact ⟨(F.B11 _ _).mp hN,(F.B11 _ _).mp hC,hmN,hmC⟩

/-- A reserved last coordinate is strictly outside both original circuits;
it can be pinned to zero for wiring equality without restricting either
source computation. -/
theorem common_spare_inputs (M:Model)(HV:Satisfies M V0.Axiom)(sN sC:SEnv M)
    (rN rC mN mC e w:M.Num)(Nout Cout:M.Str)
    (hN:GateWF M rN mN sN)(hC:GateWF M rC mC sC)
    (hn:SelectorWF M rN e Nout)(hc:PrefixSelectorWF M rC w Cout):
    let R:=suc M (M.add rN rC); let L:=M.add mN mC
    ∃ qN qC Nout' Cout',
      strict M rN R ∧ strict M rC R ∧
      PadEmit M rN mN R L sN qN ∧ PadEmit M rC mC R L sC qC ∧
      GateWF M R L qN ∧ GateWF M R L qC ∧
      SelectorPad M rN R e Nout Nout' ∧ PrefixSelectorPad M rC R w Cout Cout' ∧
      SelectorWF M R e Nout' ∧ PrefixSelectorWF M R w Cout' ∧
      (∀ g,M.le g (nv M 2)→GateWF M R L (which (sourceEnv qN qC Nout' Cout') g)) ∧
      NextWF M R e (withNext (sourceEnv qN qC Nout' Cout') (sourceEnv qN qC Nout' Cout')) :=by
  let R:=suc M (M.add rN rC)
  let L:=M.add mN mC
  obtain ⟨hrN,hrC,hmN,hmC⟩:=common_dimensions_spare M HV sN rN rC mN mC
  obtain ⟨qN,hqN,hqNW⟩:=pad_uniform_compiler M HV sN rN mN R L hrN.1 hN
  obtain ⟨qC,hqC,hqCW⟩:=pad_uniform_compiler M HV sC rC mC R L hrC.1 hC
  obtain ⟨Nout',hNo⟩:=selector_pad_exists M HV rN R e Nout
  obtain ⟨Cout',hCo⟩:=prefix_selector_pad_exists M HV rC R w Cout
  have hn':=selector_pad_WF M HV rN R e Nout Nout' hrN.1 hNo hn
  have hc':=prefix_selector_pad_WF M HV rC R w Cout Cout' hrC.1 hCo hc
  exact ⟨qN,qC,Nout',Cout',hrN,hrC,hqN,hqC,hqNW,hqCW,hNo,hCo,hn',hc',
    sourceEnv_gates M qN qC Nout' Cout' R L hqNW hqCW,
    sourceEnv_next_WF M qN qC Nout' Cout' R e hn'⟩

theorem fresh_wire_false (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L:M.Num)(he:PadEmit M r m R L s q)
    (hr:strict M r R)(W:M.Str)(hw:GateWitness M r m s W):
    ∃ Z,GateWitness M R L q Z ∧ ¬M.bit R Z ∧
      ∀ i,M.le i r→(M.bit i Z ↔ M.bit i W) :=by
  let F:=basic_facts M HV s
  obtain ⟨Z,hZ,hbits⟩:=pad_witness_extend_zero_spare M HV s q r m R L he hr.1 W hw
  refine ⟨Z,hZ,?_,?_⟩
  · intro hh
    exact hr.2 (F.B7 _ _ hr.1 ((hbits R (le_refl F _)).mp hh).1)
  · intro i hi
    exact (hbits i (le_trans F HV s _ _ _ hi hr.1)).trans ⟨And.right,fun h=>⟨hi,h⟩⟩

#print axioms common_spare_inputs
#print axioms fresh_wire_false
end ATG.PaperIVBalanced1085
