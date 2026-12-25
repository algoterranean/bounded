import PaperIVBalancedGateEmit1083

namespace ATG.PaperIVBalanced1083
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082

theorem gate_slot_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s) :
    SlotUnique M r m I := by
  intro k hk t ht i hi j hj i' hi' j' hj' hbits
  obtain ⟨a,b,c,ha,hb,hc,h,hun⟩:=hWF k hk
  have h1 := (gate_at M HV s r m k t i j a b c I hI hWF hk ht hi hj ha hb hc h).mp hbits.1
  have h2 := (gate_at M HV s r m k t i' j' a b c I hI hWF hk ht hi' hj' ha hb hc h).mp hbits.2
  have h01 := slot_zero_ne_one M HV s
  have h20 := slot_two_ne_zero M HV s
  have h21 := slot_two_ne_one M HV s
  have h02 := Ne.symm h20
  have h12 := Ne.symm h21
  unfold Slots at h1 h2
  by_cases ht0 : t=M.zero
  · subst t; by_cases htag:M.bit k (s 3) <;> simp_all
  · by_cases ht1 : t=M.one
    · subst t; by_cases htag:M.bit k (s 3) <;> simp_all
    · by_cases ht2 : t=nv M 2
      · subst t; by_cases htag:M.bit k (s 3) <;> simp_all
      · simp_all

theorem gate_occ_support (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k u a b c : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s)
    (hk : strict M k m) (hu : M.le u r) (ha : M.le a r) (hb : M.le b r) (hc : M.le c r)
    (h : Triple M r k a b c s) (ho : OccM M r k u I) : u=a ∨ u=b ∨ u=c := by
  obtain ⟨t,ht,j,hj,hc'|hc'⟩:=ho
  · have hp:=(gate_at M HV s r m k t u j a b c I hI hWF hk ht hu hj ha hb hc h).mp hc'
    unfold Slots at hp
    rcases hp with ⟨_,h1|h1⟩|⟨_,h1|h1|h1⟩
    · exact Or.inl h1.2.1
    · exact Or.inr (Or.inr h1.2.1)
    · exact Or.inl h1.2.1
    · exact Or.inr (Or.inl h1.2.1)
    · exact Or.inr (Or.inr h1.2.1)
  · have hp:=(gate_at M HV s r m k t j u a b c I hI hWF hk ht hj hu ha hb hc h).mp hc'
    unfold Slots at hp
    rcases hp with ⟨_,h1|h1⟩|⟨_,h1|h1|h1⟩
    · exact Or.inr (Or.inl h1.2.2)
    · exact Or.inr (Or.inr h1.2.2)
    · exact Or.inl h1.2.2
    · exact Or.inr (Or.inl h1.2.2)
    · exact Or.inr (Or.inr h1.2.2)

theorem gate_width (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s) :
    Eval M (numEnv r m) (strEnv I I) rowWidth := by
  rw [rowWidth_semantics]
  simp only [numEnv,strEnv,if_true,if_false,Nat.one_ne_zero]
  intro k hk hks a ha b hb c hc d hd hdist hocc
  obtain ⟨x,y,z,hx,hy,hz,h,hun⟩:=hWF k hks
  exact four_cannot_use_three a b c d x y z hdist
    (gate_occ_support M HV s r m k a x y z I hI hWF hks ha hx hy hz h hocc.1)
    (gate_occ_support M HV s r m k b x y z I hI hWF hks hb hx hy hz h hocc.2.1)
    (gate_occ_support M HV s r m k c x y z I hI hWF hks hc hx hy hz h hocc.2.2.1)
    (gate_occ_support M HV s r m k d x y z I hI hWF hks hd hx hy hz h hocc.2.2.2)

theorem gate_legal (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s) :
    Eval M (numEnv r m) (strEnv I I) inputWellFormed ∧ Eval M (numEnv r m) (strEnv I I) rowWidth := by
  refine ⟨?_,gate_width M HV s r m I hI hWF⟩
  rw [inputWF_semantics]
  simpa only [numEnv,strEnv,if_true,if_false,Nat.one_ne_zero] using gate_slot_unique M HV s r m I hI hWF

end ATG.PaperIVBalanced1083
