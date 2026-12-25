import PaperIVBalancedCmpAddress1085

namespace ATG.PaperIVBalanced1085
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083 PaperIVBalanced1084

def CmpAt (M:Model) (rp r m w k a:M.Num) (j:Nat) (s:SEnv M) : Prop :=
  (strict M k m ∧ M.le a rp ∧ tableM M rp k a (s j)) ∨
    (k=m ∧ a=auxM M rp M.zero M.zero) ∨
    (k=cmpFinalM M m w ∧ a=auxM M rp w M.zero) ∨
    ∃ i,strict M i w ∧ ∃ l,M.le l (nv M 3) ∧ k=cmpRowM M m i l ∧ CmpRecipe M rp r i l a j s

theorem cmp_table_at (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w k a:M.Num) (j:Nat) (h:CmpEmit M rp r m w s q)
    (hk:strict M k (cmpCountM M m w)) (ha:M.le a (cmpMaxM M rp w)) (hj:j<3) :
    tableM M (cmpMaxM M rp w) k a (q j) ↔ CmpAt M rp r m w k a j s := by
  let F:=basic_facts M HV s
  let R:=cmpMaxM M rp w
  have hinj (k' a':M.Num) (ha':M.le a' R) (he:indexM M R k a=indexM M R k' a') : k=k' ∧ a=a' :=
    rect_unique_general F HV s k k' a a' (suc M R) ((F.B11 _ _).mp ha) ((F.B11 _ _).mp ha') he
  unfold tableM
  rw [h.1 j hj _ (glue_addr_bound M HV s R (cmpCountM M m w) k a hk ha)]
  constructor
  · rintro (⟨k',_,hk',a',ha',hb,he⟩|he|he|⟨i,_,hi,l,hl,a',ha',he,hr⟩)
    · obtain ⟨rfl,rfl⟩:=hinj k' a' (cmp_old_coord M HV s rp w a' ha') he
      exact Or.inl ⟨hk',ha',hb⟩
    · exact Or.inr (Or.inl (hinj m _ (cmp_state_bound M HV s rp w M.zero (F.B9 _)) he))
    · exact Or.inr (Or.inr (Or.inl (hinj (cmpFinalM M m w) _ (cmp_state_bound M HV s rp w w (le_refl F _)) he)))
    · obtain ⟨hk',ha''⟩:=hinj _ _ ha' he
      rw [←ha''] at hr
      exact Or.inr (Or.inr (Or.inr ⟨i,hi,l,hl,hk',hr⟩))
  · rintro (⟨hk',ha',hb⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨i,hi,l,hl,rfl,hr⟩)
    · exact Or.inl ⟨k,hk'.1,hk',a,ha',hb,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hi.1,hi,l,hl,a,ha,rfl,hr⟩))

theorem cmp_old_table (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w k a:M.Num) (j:Nat) (h:CmpEmit M rp r m w s q) (hk:strict M k m)
    (ha:M.le a (cmpMaxM M rp w)) (hj:j<3) :
    tableM M (cmpMaxM M rp w) k a (q j) ↔ M.le a rp ∧ tableM M rp k a (s j) := by
  let F:=basic_facts M HV s
  rw [cmp_table_at M HV s q rp r m w k a j h (cmp_older_bound M HV s m w k hk) ha hj]
  constructor
  · rintro (⟨_,ha',hb⟩|⟨he,_⟩|⟨he,_⟩|⟨i,hi,l,hl,he,_⟩)
    · exact ⟨ha',hb⟩
    · exact False.elim (hk.2 he)
    · exact False.elim (hk.2 (F.B7 _ _ hk.1 (he ▸ (cmp_init_lt_final M HV s m w).1)))
    · exact False.elim (hk.2 (F.B7 _ _ hk.1 (he ▸ (cmp_tail_gt_init M HV s m i l).1)))
  · exact fun hh=>Or.inl ⟨hk,hh⟩

theorem cmp_init_table (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w a:M.Num) (j:Nat) (h:CmpEmit M rp r m w s q)
    (ha:M.le a (cmpMaxM M rp w)) (hj:j<3) :
    tableM M (cmpMaxM M rp w) m a (q j) ↔ a=auxM M rp M.zero M.zero := by
  rw [cmp_table_at M HV s q rp r m w m a j h (cmp_init_bound M HV s m w) ha hj]
  constructor
  · rintro (⟨hs,_,_⟩|⟨_,he⟩|⟨he,_⟩|⟨i,hi,l,hl,he,_⟩)
    · exact False.elim (hs.2 rfl)
    · exact he
    · exact False.elim ((cmp_init_lt_final M HV s m w).2 he)
    · exact False.elim ((cmp_tail_gt_init M HV s m i l).2 he)
  · exact fun he=>Or.inr (Or.inl ⟨rfl,he⟩)

theorem cmp_final_table (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w a:M.Num) (j:Nat) (h:CmpEmit M rp r m w s q)
    (ha:M.le a (cmpMaxM M rp w)) (hj:j<3) :
    tableM M (cmpMaxM M rp w) (cmpFinalM M m w) a (q j) ↔ a=auxM M rp w M.zero := by
  let F:=basic_facts M HV s
  rw [cmp_table_at M HV s q rp r m w _ a j h ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩ ha hj]
  constructor
  · rintro (⟨hs,_,_⟩|⟨he,_⟩|⟨_,he⟩|⟨i,hi,l,hl,he,_⟩)
    · exact False.elim (hs.2 (F.B7 _ _ hs.1 (cmp_init_lt_final M HV s m w).1))
    · exact False.elim ((cmp_init_lt_final M HV s m w).2 he.symm)
    · exact he
    · exact False.elim ((cmp_row_lt_final M HV s m w i l hi hl).2 he.symm)
  · exact fun he=>Or.inr (Or.inr (Or.inl ⟨rfl,he⟩))

theorem cmp_tail_table (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w i l a:M.Num) (j:Nat) (h:CmpEmit M rp r m w s q)
    (hi:strict M i w) (hl:M.le l (nv M 3)) (ha:M.le a (cmpMaxM M rp w)) (hj:j<3) :
    tableM M (cmpMaxM M rp w) (cmpRowM M m i l) a (q j) ↔ CmpRecipe M rp r i l a j s := by
  let F:=basic_facts M HV s
  rw [cmp_table_at M HV s q rp r m w _ a j h (cmp_row_bound M HV s m w i l hi hl) ha hj]
  constructor
  · rintro (⟨hs,_,_⟩|⟨he,_⟩|⟨he,_⟩|⟨i',hi',l',hl',he,hr⟩)
    · exact False.elim (hs.2 (F.B7 _ _ hs.1 (cmp_tail_gt_init M HV s m i l).1))
    · exact False.elim ((cmp_tail_gt_init M HV s m i l).2 he.symm)
    · exact False.elim ((cmp_row_lt_final M HV s m w i l hi hl).2 he)
    · obtain ⟨rfl,rfl⟩:=cmp_tail_injective M HV s m i i' l l' hl hl' he
      exact hr
  · exact fun hr=>Or.inr (Or.inr (Or.inr ⟨i,hi,l,hl,rfl,hr⟩))

theorem cmp_old_tag (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w k:M.Num) (h:CmpEmit M rp r m w s q) (hk:strict M k m) :
    M.bit k (q 3) ↔ M.bit k (s 3) := by
  let F:=basic_facts M HV s
  rw [h.2 _ (cmp_older_bound M HV s m w k hk)]
  constructor
  · rintro (⟨_,hb⟩|⟨i,_,hi,he⟩)
    · exact hb
    · exact False.elim (hk.2 (F.B7 _ _ hk.1 (he ▸ (cmp_tail_gt_init M HV s m i (nv M 2)).1)))
  · exact fun hb=>Or.inl ⟨hk,hb⟩

theorem cmp_init_tag (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w:M.Num) (h:CmpEmit M rp r m w s q) : ¬M.bit m (q 3) := by
  rw [h.2 _ (cmp_init_bound M HV s m w)]
  rintro (⟨h',_⟩|⟨i,_,hi,he⟩)
  · exact h'.2 rfl
  · exact (cmp_tail_gt_init M HV s m i (nv M 2)).2 he

theorem cmp_final_tag (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w:M.Num) (h:CmpEmit M rp r m w s q) : ¬M.bit (cmpFinalM M m w) (q 3) := by
  let F:=basic_facts M HV s
  rw [h.2 _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩]
  rintro (⟨hs,_⟩|⟨i,_,hi,he⟩)
  · exact hs.2 (F.B7 _ _ hs.1 (cmp_init_lt_final M HV s m w).1)
  · exact (cmp_row_lt_final M HV s m w i (nv M 2) hi (nv_le F 2 3 (by decide))).2 he.symm

theorem cmp_tail_tag (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m w i l:M.Num) (h:CmpEmit M rp r m w s q) (hi:strict M i w) (hl:M.le l (nv M 3)) :
    M.bit (cmpRowM M m i l) (q 3) ↔ l=nv M 2 := by
  let F:=basic_facts M HV s
  rw [h.2 _ (cmp_row_bound M HV s m w i l hi hl)]
  constructor
  · rintro (⟨hs,_⟩|⟨i',_,hi',he⟩)
    · exact False.elim (hs.2 (F.B7 _ _ hs.1 (cmp_tail_gt_init M HV s m i l).1))
    · exact (cmp_tail_injective M HV s m i i' l (nv M 2) hl (nv_le F 2 3 (by decide)) he).2
  · intro he; subst l; exact Or.inr ⟨i,hi.1,hi,rfl⟩

end ATG.PaperIVBalanced1085
