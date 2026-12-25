import PaperIVBalancedCmpEmit1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

theorem cmp_max_eq (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (rp w:M.Num) :
    cmpMaxM M rp w=M.add (suc M rp) (M.mul w (nv M 4)) := by
  unfold cmpMaxM auxM
  rw [(basic_facts M HV s).B3]

theorem cmp_old_coord (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (rp w a:M.Num)
    (ha:M.le a rp) : M.le a (cmpMaxM M rp w) := by
  let F:=basic_facts M HV s
  rw [cmp_max_eq M HV s]
  exact le_trans F HV s _ _ _ (le_suc F _ _ ha) (F.B8 _ _)

theorem cmp_aux_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (rp w i j:M.Num)
    (hi:strict M i w) (hj:M.le j (nv M 3)) : M.le (auxM M rp i j) (cmpMaxM M rp w) := by
  let F:=basic_facts M HV s
  have hs:=rect_inside_general F HV s i i j (nv M 4) (le_refl F _) ((F.B11 _ _).mp hj)
  have hb:=strict_le_trans F HV s _ _ _ hs (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hi))
  rw [cmp_max_eq M HV s]
  exact add_le_add_left F HV s _ _ _ hb.1

theorem cmp_state_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (rp w i:M.Num)
    (hi:M.le i w) : M.le (auxM M rp i M.zero) (cmpMaxM M rp w) := by
  let F:=basic_facts M HV s
  rw [cmp_max_eq M HV s]
  unfold auxM
  rw [F.B3]
  exact add_le_add_left F HV s _ _ _ (mul_mono F HV s _ _ _ hi)

theorem cmp_row_lt_final (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m w i l:M.Num)
    (hi:strict M i w) (hl:M.le l (nv M 3)) : strict M (cmpRowM M m i l) (cmpFinalM M m w) := by
  let F:=basic_facts M HV s
  have h:=rect_inside_general F HV s i i l (nv M 4) (le_refl F _) ((F.B11 _ _).mp hl)
  have hb:=strict_le_trans F HV s _ _ _ h (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hi))
  exact add_strict_left F HV s _ _ _ hb

theorem cmp_row_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m w i l:M.Num)
    (hi:strict M i w) (hl:M.le l (nv M 3)) : strict M (cmpRowM M m i l) (cmpCountM M m w) :=
  strict_le_trans (basic_facts M HV s) HV s _ _ _ (cmp_row_lt_final M HV s m w i l hi hl)
    (le_suc (basic_facts M HV s) _ _ (le_refl (basic_facts M HV s) _))

theorem cmp_init_lt_final (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m w:M.Num) :
    strict M m (cmpFinalM M m w) := by
  let F:=basic_facts M HV s
  exact strict_le_trans F HV s _ _ _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩ (F.B8 _ _)

theorem cmp_init_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m w:M.Num) :
    strict M m (cmpCountM M m w) :=
  strict_le_trans (basic_facts M HV s) HV s _ _ _ (cmp_init_lt_final M HV s m w)
    (le_suc (basic_facts M HV s) _ _ (le_refl (basic_facts M HV s) _))

theorem cmp_older_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m w k:M.Num)
    (hk:strict M k m) : strict M k (cmpCountM M m w) :=
  strict_le_trans (basic_facts M HV s) HV s _ _ _ hk (cmp_init_bound M HV s m w).1

theorem cmp_tail_gt_init (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m i l:M.Num) :
    strict M m (cmpRowM M m i l) := by
  let F:=basic_facts M HV s
  exact strict_le_trans F HV s _ _ _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩ (F.B8 _ _)

theorem cmp_tail_injective (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m i i' l l':M.Num)
    (hl:M.le l (nv M 3)) (hl':M.le l' (nv M 3))
    (h:cmpRowM M m i l=cmpRowM M m i' l') : i=i' ∧ l=l' := by
  let F:=basic_facts M HV s
  exact rect_unique_general F HV s i i' l l' (nv M 4) ((F.B11 _ _).mp hl) ((F.B11 _ _).mp hl')
    (add_cancel_left F HV s (suc M m) _ _ h)

theorem cmp_row_coverage (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m w k:M.Num)
    (hk:strict M k (cmpCountM M m w)) :
    strict M k m ∨ k=m ∨ k=cmpFinalM M m w ∨
      ∃ i,strict M i w ∧ ∃ l,M.le l (nv M 3) ∧ k=cmpRowM M m i l := by
  let F:=basic_facts M HV s
  by_cases ho:strict M k m
  · exact Or.inl ho
  by_cases hm:k=m
  · exact Or.inr (Or.inl hm)
  by_cases hf:k=cmpFinalM M m w
  · exact Or.inr (Or.inr (Or.inl hf))
  have hmk:M.le m k := by
    rcases F.B10 k m with hk|hk
    · exact False.elim (ho ⟨hk,hm⟩)
    · exact hk
  have hsm:=suc_le_of_strict F _ _ ⟨hmk,Ne.symm hm⟩
  obtain ⟨d,hd⟩:=(le_difference F HV s _ _).mp hsm
  have hf':strict M k (cmpFinalM M m w):=⟨(F.B11 _ _).mpr hk,hf⟩
  have hb:strict M d (M.mul w (nv M 4)) := by
    constructor
    · rcases F.B10 d (M.mul w (nv M 4)) with h|h
      · exact h
      · have he:=F.B7 _ _ hf'.1 (by rw [←hd]; exact add_le_add_left F HV s _ _ (suc M m) h)
        exact False.elim (hf'.2 he)
    · intro he
      exact hf'.2 (by rw [←hd,he];rfl)
  obtain ⟨i,hi,l,hl,hdi⟩:=rectangle_coverage M HV s w (nv M 4) d
    (nv_ne F 4 0 (by decide)) hb
  exact Or.inr (Or.inr (Or.inr ⟨i,hi,l,(F.B11 _ _).mpr hl,by rw [←hd,hdi];rfl⟩))

end ATG.PaperIVBalanced1085
