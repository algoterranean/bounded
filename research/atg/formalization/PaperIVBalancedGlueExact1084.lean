import PaperIVBalancedGlue1084

namespace ATG.PaperIVBalanced1084
open ATG.TwoSorted FullFormula
open ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082 PaperIVBalanced1083

theorem glue_old_row_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (m e k:M.Num)
    (hk:strict M k m) : strict M k (glueCountM M m e) :=
  strict_le_trans (basic_facts M HV s) HV s _ _ _ hk ((basic_facts M HV s).B8 _ _)

theorem glue_addr_bound (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M) (rp m k a:M.Num)
    (hk:strict M k m) (ha:M.le a rp) :
    strict M (indexM M rp k a) (M.mul m (suc M rp)) := by
  let F:=basic_facts M HV s
  exact strict_le_trans F HV s _ _ _ (rect_inside_general F HV s k k a (suc M rp)
    (le_refl F _) ((F.B11 _ _).mp ha))
    (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk))

theorem glue_new_addr_not_old (M:Model) (HV:Satisfies M V0.Axiom) (s:SEnv M)
    (rp m e g i a:M.Num) : ¬strict M (indexM M rp (glueRowM M m i g e) a) (M.mul m (suc M rp)) := by
  let F:=basic_facts M HV s
  intro h
  have hle : M.le (M.mul m (suc M rp)) (indexM M rp (glueRowM M m i g e) a) :=
    le_trans F HV s _ _ _ (mul_mono F HV s _ _ _ (glue_row_ge M HV s m e i g)) (F.B8 _ _)
  exact h.2 (F.B7 _ _ h.1 hle)

theorem glue_old_table (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z k a:M.Num) (j:Nat) (h:GlueEmit M rp r m e z s q)
    (hk:strict M k m) (ha:M.le a rp) (hj:j<3) :
    tableM M rp k a (q j) ↔ tableM M rp k a (s j) := by
  let F:=basic_facts M HV s
  have hb:=glue_addr_bound M HV s rp m k a hk ha
  unfold tableM
  rw [h.1 j hj _ (glue_addr_bound M HV s rp (glueCountM M m e) k a (glue_old_row_bound M HV s m e k hk) ha)]
  constructor
  · rintro (⟨_,hh⟩|⟨g,hg,i,hi,v,hv,he,hr⟩)
    · exact hh
    · rw [he] at hb
      exact False.elim (glue_new_addr_not_old M HV s rp m e g i v hb)
  · exact fun hh=>Or.inl ⟨hb,hh⟩

theorem glue_new_table (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z i g a:M.Num) (j:Nat) (h:GlueEmit M rp r m e z s q)
    (hi:M.le i e) (hg:M.le g M.one) (ha:M.le a rp) (hj:j<3) :
    tableM M rp (glueRowM M m i g e) a (q j) ↔ GlueRecipe M r i g a z j s := by
  let F:=basic_facts M HV s
  unfold tableM
  rw [h.1 j hj _ (glue_addr_bound M HV s rp (glueCountM M m e) _ a (glue_row_bound M HV s m e i g hi hg) ha)]
  constructor
  · rintro (⟨hh,_⟩|⟨g',hg',i',hi',a',ha',he,hr⟩)
    · exact False.elim (glue_new_addr_not_old M HV s rp m e g i a hh)
    · obtain ⟨he1,rfl⟩:=rect_unique_general F HV s _ _ a a' (suc M rp)
        ((F.B11 _ _).mp ha) ((F.B11 _ _).mp ha') he
      have he2:=add_cancel_left F HV s m _ _ he1
      obtain ⟨rfl,rfl⟩:=rect_unique_general F HV s g g' i i' (suc M e)
        ((F.B11 _ _).mp hi) ((F.B11 _ _).mp hi') he2
      exact hr
  · exact fun hh=>Or.inr ⟨g,hg,i,hi,a,ha,rfl,hh⟩

theorem glue_old_tag (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z k:M.Num) (h:GlueEmit M rp r m e z s q) (hk:strict M k m) :
    M.bit k (q 3) ↔ M.bit k (s 3) := by
  rw [h.2 _ (glue_old_row_bound M HV s m e k hk)]
  simp [hk]

theorem glue_new_tag (M:Model) (HV:Satisfies M V0.Axiom) (s q:SEnv M)
    (rp r m e z g i:M.Num) (h:GlueEmit M rp r m e z s q)
    (hi:M.le i e) (hg:M.le g M.one) :
    ¬M.bit (glueRowM M m i g e) (q 3) := by
  let F:=basic_facts M HV s
  intro hb
  have hl := ((h.2 _ (glue_row_bound M HV s m e i g hi hg)).mp hb).1
  exact hl.2 (F.B7 _ _ hl.1 (glue_row_ge M HV s m e i g))

end ATG.PaperIVBalanced1084
