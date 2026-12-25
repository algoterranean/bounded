import PaperIVBalancedGateLegal1083

namespace ATG.PaperIVBalanced1083
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082

noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def GateSem (M : Model) (k a b c : M.Num) (s : SEnv M) (W : M.Str) : Prop :=
  if M.bit k (s 3) then (M.bit c W ↔ M.bit a W ∧ M.bit b W)
  else (M.bit c W ↔ Xor (M.bit a W) (M.bit b W))

theorem gate_slot_sem (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t a b c : M.Num) (I W : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s)
    (hk : strict M k m) (ht : M.le t (nv M 2)) (ha : M.le a r) (hb : M.le b r) (hc : M.le c r)
    (h : Triple M r k a b c s) :
    SlotTruth M false r k t I W ↔ ∃ i,M.le i r ∧ ∃ j,M.le j r ∧
      Slots M k t i j a b c s ∧ M.bit i W ∧ M.bit j W := by
  change (∃ i,M.le i r ∧ ∃ j,M.le j r ∧ M.bit (coeffM M r k t i j) I ∧ M.bit i W ∧ M.bit j W) ↔ _
  constructor
  · rintro ⟨i,hi,j,hj,hbit,hv,hv'⟩
    exact ⟨i,hi,j,hj,(gate_at M HV s r m k t i j a b c I hI hWF hk ht hi hj ha hb hc h).mp hbit,hv,hv'⟩
  · rintro ⟨i,hi,j,hj,hbit,hv,hv'⟩
    exact ⟨i,hi,j,hj,(gate_at M HV s r m k t i j a b c I hI hWF hk ht hi hj ha hb hc h).mpr hbit,hv,hv'⟩

theorem gate_row_sem (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k a b c : M.Num) (I W : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s)
    (hk : strict M k m) (ha : M.le a r) (hb : M.le b r) (hc : M.le c r)
    (h : Triple M r k a b c s) :
    ¬RowTruth M false r k I W ↔ GateSem M k a b c s W := by
  let F:=basic_facts M HV s
  have h01 := slot_zero_ne_one M HV s
  have h20 := slot_two_ne_zero M HV s
  have h21 := slot_two_ne_one M HV s
  unfold RowTruth GateSem
  rw [gate_slot_sem M HV s r m k M.zero a b c I W hI hWF hk (F.B9 _) ha hb hc h,
      gate_slot_sem M HV s r m k M.one a b c I W hI hWF hk (slot_one_le_two M HV s) ha hb hc h,
      gate_slot_sem M HV s r m k (nv M 2) a b c I W hI hWF hk (le_refl F _) ha hb hc h]
  unfold Slots
  by_cases hg:M.bit k (s 3)
  · simp only [hg,if_true,true_and,not_true_eq_false,false_and,or_false,h01,Ne.symm h01,h20,h21,
      Ne.symm h20,Ne.symm h21,true_and,false_or,or_false,exists_eq_left',and_self]
    simp [ha,hb,hc,Xor]
    tauto
  · simp only [hg,if_false,false_and,not_false_eq_true,true_and,false_or,h01,Ne.symm h01,h20,h21,
      Ne.symm h20,Ne.symm h21,true_and,false_or,or_false,exists_eq_left',and_self]
    simp [ha,hb,hc,Xor]
    tauto

def GateWitness (M : Model) (r m : M.Num) (s : SEnv M) (W : M.Str) : Prop :=
  VLayout M r W ∧ ∀ k,strict M k m→∀ a b c,M.le a r→M.le b r→M.le c r→
    Triple M r k a b c s→GateSem M k a b c s W

theorem gate_vector_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s) :
    Holds M (numEnv r m) (fun _=>I) vectorOnly ↔ ∃ W,GateWitness M r m s W := by
  have hlegal:= (gate_legal M HV s r m I hI hWF).1
  have hl (W : M.Str) : Eval M (numEnv r m) (strEnv I W) vectorLayout ↔ VLayout M r W :=
    vectorLayout_semantics _ _ _
  have hr (W : M.Str) : Eval M (numEnv r m) (strEnv I W) (rowChecks false) ↔
      ∀ k,strict M k m→¬RowTruth M false r k I W := by
    rw [rowChecks_semantics]
    simp only [numEnv,strEnv,if_true,if_false,Nat.one_ne_zero]
    exact ⟨fun h k hk=>h k hk.1 hk,fun h k _ hk=>h k hk⟩
  constructor
  · rintro ⟨W,hW⟩
    change Eval M (numEnv r m) (push W (fun _=>I)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec) at hW
    rw [eval_subBound,substEnv M I W] at hW
    refine ⟨W,(hl W).mp hW.2.1,?_⟩
    intro k hk a b c ha hb hc h
    exact (gate_row_sem M HV s r m k a b c I W hI hWF hk ha hb hc h).mp ((hr W).mp hW.2.2 k hk)
  · rintro ⟨W,hW,hsem⟩
    refine ⟨W,?_⟩
    change Eval M (numEnv r m) (push W (fun _=>I)) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
    rw [eval_subBound,substEnv M I W]
    refine ⟨(input_independent M (numEnv r m) I I W).mp hlegal,(hl W).mpr hW,(hr W).mpr ?_⟩
    intro k hk
    obtain ⟨a,b,c,ha,hb,hc,h,hun⟩:=hWF k hk
    exact (gate_row_sem M HV s r m k a b c I W hI hWF hk ha hb hc h).mpr (hsem k hk a b c ha hb hc h)

theorem uniform_gate_sparse_reduction (M : Model) (HV : Satisfies M V0.Axiom) (r m : M.Num)
    (s : SEnv M) (hWF : GateWF M r m s) :
    ∃ I rp O,GateWord M r m s I ∧ suc M rp=rectAreaM M r m ∧ EmittedWord M r m I O ∧
      Eval M (numEnv rp (outRowsM M r m)) (strEnv O O) inputWellFormed ∧
      Eval M (numEnv rp (outRowsM M r m)) (strEnv O O) sparseInput ∧
      (Holds M (numEnv rp (outRowsM M r m)) (fun _=>O) sparseRankOnly ↔ ∃ W,GateWitness M r m s W) := by
  obtain ⟨I,hI⟩:=gateWord_exists M HV (numEnv r m) s
  obtain ⟨hw,hs⟩:=gate_legal M HV s r m I hI hWF
  obtain ⟨rp,O,hd,he,hi,hs',hiff⟩:=uniform_emitted_sparse_reduction M HV r m I hw hs
  exact ⟨I,rp,O,hI,hd,he,hi,hs',hiff.trans (gate_vector_iff M HV s r m I hI hWF)⟩

end
end ATG.PaperIVBalanced1083
