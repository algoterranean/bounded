import PaperIVBalancedPadLegal1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084
set_option maxHeartbeats 2000000

/-- Marker-safe copying in either direction. The old marker is not
mistaken for a new live coordinate when padding. -/
def resizeBit (u r R:E):P :=
  or (eq u (dim R)) (and (le u r) (and (le u R) (bit u 0)))

theorem resize_vector (M:Model)(HV:Satisfies M V0.Axiom)(r R:M.Num)(W:M.Str)
    (hz:M.bit M.zero W):
    ∃ Z,VLayout M R Z ∧ ∀ i,M.le i r→M.le i R→(M.bit i Z ↔ M.bit i W) :=by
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
  have hb (i:M.Num)(hi:M.le i r)(hI:M.le i R):M.bit i Z ↔ M.bit i W :=by
    have hs:strict M i (suc M R):=(F.B11 _ _).mp hI
    rw [hh _ (strict_le_trans F HV s _ _ _ hs (le_suc F _ _ (le_refl F _)))]
    exact ⟨fun h=>(h.resolve_left hs.2).2.2,fun h=>Or.inr ⟨hi,hI,h⟩⟩
  exact ⟨Z,⟨hZ,hm,(hb _ (F.B9 _) (F.B9 _)).mpr hz⟩,hb⟩

theorem pad_gate_sem_preserved (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L k a b c:M.Num)(he:PadEmit M r m R L s q)
    (hk:strict M k L)(ho:strict M k m)(W Z:M.Str)
    (ha:M.bit a Z ↔ M.bit a W)(hb:M.bit b Z ↔ M.bit b W)(hc:M.bit c Z ↔ M.bit c W):
    GateSem M k a b c q Z ↔ GateSem M k a b c s W :=by
  unfold GateSem
  rw [pad_old_tag M HV s q r m R L k he hk ho,ha,hb,hc]

theorem pad_witness_extend (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L:M.Num)(he:PadEmit M r m R L s q)
    (hr:M.le r R)(hm:M.le m L)(W:M.Str)(hw:GateWitness M r m s W):
    ∃ Z,GateWitness M R L q Z ∧ ∀ i,M.le i r→(M.bit i Z ↔ M.bit i W) :=by
  let F:=basic_facts M HV s
  obtain ⟨Z,hZ,hbits⟩:=resize_vector M HV r R W hw.1.2.2
  have hcopy (i:M.Num)(hi:M.le i r):M.bit i Z ↔ M.bit i W :=
    hbits i hi (le_trans F HV s _ _ _ hi hr)
  refine ⟨Z,⟨hZ,?_⟩,hcopy⟩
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

theorem pad_witness_project (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L:M.Num)(he:PadEmit M r m R L s q)
    (hr:M.le r R)(hm:M.le m L)(Z:M.Str)(hz:GateWitness M R L q Z):
    ∃ W,GateWitness M r m s W ∧ ∀ i,M.le i r→(M.bit i Z ↔ M.bit i W) :=by
  let F:=basic_facts M HV s
  obtain ⟨W,hW,hbits⟩:=resize_vector M HV R r Z hz.1.2.2
  have hcopy (i:M.Num)(hi:M.le i r):M.bit i Z ↔ M.bit i W :=
    (hbits i (le_trans F HV s _ _ _ hi hr) hi).symm
  refine ⟨W,⟨hW,?_⟩,hcopy⟩
  intro k hk a b c ha hb hc ht
  have hk':=strict_le_trans F HV s _ _ _ hk hm
  have ha':=le_trans F HV s _ _ _ ha hr
  have hb':=le_trans F HV s _ _ _ hb hr
  have hc':=le_trans F HV s _ _ _ hc hr
  have ht':=(pad_old_triple M HV s q r m R L k a b c he hk' hk ha' hb' hc').mpr ⟨ha,hb,hc,ht⟩
  exact (pad_gate_sem_preserved M HV s q r m R L k a b c he hk' hk W Z
    (hcopy _ ha) (hcopy _ hb) (hcopy _ hc)).mp (hz.2 k hk' a b c ha' hb' hc' ht')

theorem pad_gate_witness_iff (M:Model)(HV:Satisfies M V0.Axiom)(s q:SEnv M)
    (r m R L:M.Num)(he:PadEmit M r m R L s q)(hr:M.le r R)(hm:M.le m L):
    (∃ Z,GateWitness M R L q Z) ↔ ∃ W,GateWitness M r m s W :=by
  constructor
  · rintro ⟨Z,hZ⟩
    obtain ⟨W,hW,_⟩:=pad_witness_project M HV s q r m R L he hr hm Z hZ
    exact ⟨W,hW⟩
  · rintro ⟨W,hW⟩
    obtain ⟨Z,hZ,_⟩:=pad_witness_extend M HV s q r m R L he hr hm W hW
    exact ⟨Z,hZ⟩

#print axioms resize_vector
#print axioms pad_gate_witness_iff
end ATG.PaperIVBalanced1085
