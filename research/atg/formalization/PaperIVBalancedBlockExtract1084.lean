import PaperIVBalancedSourceFormula1084

/-! Literal projection of each block assignment string in V0. This
does not assume closure under coordinate slicing: bounded comprehension
constructs the actual projected witness with the marker. -/
namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P

def projectBlockBit (u r g:E) : P :=
  or (eq u (dim r)) (and (le u r) (bit (blockWire r g u) 0))

theorem project_block_exists (M:Model) (HV:Satisfies M V0.Axiom) (r g:M.Num) (W:M.Str) :
    ∃ Z,M.le (M.length Z) (suc M (suc M r)) ∧ M.bit (suc M r) Z ∧
      ∀ i,M.le i r→(M.bit i Z ↔ M.bit (blockWireM M r g i) W) := by
  let s:SEnv M:=fun _=>W
  let n:NEnv M:=fun j=>if j=0 then r else g
  let F:=basic_facts M HV s
  let b:=suc M (suc M r)
  obtain ⟨Z,hZ,h⟩:=comprehension_of_satisfies M HV ((projectBlockBit (free 0) (free 1) (free 2)) 0) n s b
  have h' (u:M.Num) (hu:strict M u b) :
      M.bit u Z ↔ u=suc M r ∨ M.le u r ∧ M.bit (blockWireM M r g u) W := by
    simpa [projectBlockBit,blockWire,blockWireM,blockPos,blockPosM,dim,free,eq,le,bit,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,succ,Eval,evalTerm,push,
      evalNatTerm_generic,suc,n,s,b,strict] using h u hu
  have hm:M.bit (suc M r) Z := (h' _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  refine ⟨Z,hZ,hm,?_⟩
  intro i hi
  have hi' := (F.B11 _ _).mp hi
  rw [h' _ (strict_le_trans F HV s _ _ _ hi' (le_suc F _ _ (le_refl F _)))]
  exact ⟨fun h=>(h.resolve_left hi'.2).2,fun h=>Or.inr ⟨hi,h⟩⟩

theorem block_extract_gate_witness (M:Model) (HV:Satisfies M V0.Axiom) (r m rp g:M.Num)
    (s:SEnv M) (W:M.Str) (hg:M.le g (nv M 2)) (h:BlockWitness M r m rp s W)
    (hc:M.bit (blockWireM M r g M.zero) W) :
    ∃ Z,GateWitness M r m (which s g) Z ∧
      ∀ i,M.le i r→(M.bit i Z ↔ M.bit (blockWireM M r g i) W) := by
  let F:=basic_facts M HV s
  obtain ⟨Z,hZ,hm,hb⟩:=project_block_exists M HV r g W
  refine ⟨Z,⟨⟨hZ,hm,(hb _ (F.B9 _)).mpr hc⟩,?_⟩,hb⟩
  intro k hk a b c ha hd he ht
  have hv:=h.2 g hg k hk a b c ha hd he ht
  unfold BlockGate at hv
  unfold GateSem
  by_cases ht:M.bit k (which s g 3)
  · simp only [ht,if_true] at hv ⊢
    rw [hb a ha,hb b hd,hb c he]
    exact hv
  · simp only [ht,if_false] at hv ⊢
    rw [hb a ha,hb b hd,hb c he]
    exact hv
end
end ATG.PaperIVBalanced1084
