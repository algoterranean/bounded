import PaperIDFAProductPrefix
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

def Block (M : Model) (χ : M.Num→Prop) (t b : M.Num) : Prop :=
  M.le b t∧∀ i,strict M i t→(χ i↔M.le b i)

def ParserInv (M : Model) (χ : M.Num→Prop) (h t b : M.Num) : Prop :=
  Block M χ t b∨(b=suc M h∧¬∃ c,Block M χ t c)

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem block_unique {χ : M.Num→Prop} {t b c : M.Num}
    (hb:Block M χ t b) (hc:Block M χ t c) : b=c := by
  apply Classical.byContradiction
  intro hne
  rcases F.B10 b c with h|h
  · have hbt:=strict_le_trans F B S _ _ _ ⟨h,hne⟩ hc.1
    have hx:χ b := (hb.2 b hbt).mpr (le_refl F _)
    exact hne (F.B7 _ _ h ((hc.2 b hbt).mp hx))
  · have hct:=strict_le_trans F B S _ _ _ ⟨h,Ne.symm hne⟩ hb.1
    have hx:χ c := (hc.2 c hct).mpr (le_refl F _)
    exact hne (F.B7 _ _ ((hb.2 c hct).mp hx) h)

theorem block_zero (χ : M.Num→Prop) : Block M χ M.zero M.zero := by
  refine ⟨le_refl F _,?_⟩
  intro i hi
  exact False.elim (hi.2 (F.B7 _ _ hi.1 (F.B9 _)))

theorem earlier_or_last (i t : M.Num) (hi:strict M i (suc M t)) : strict M i t∨i=t := by
  have h: M.le i t := (F.B11 _ _).mpr hi
  by_cases he:i=t
  · exact Or.inr he
  · exact Or.inl ⟨h,he⟩

theorem block_extend_one {χ : M.Num→Prop} {t b : M.Num} (hb:Block M χ t b) (hx:χ t) :
    Block M χ (suc M t) b := by
  refine ⟨le_suc F _ _ hb.1,?_⟩
  intro i hi
  rcases earlier_or_last F B S _ _ hi with hi'|rfl
  · exact hb.2 i hi'
  · exact ⟨fun _=>hb.1,fun _=>hx⟩

theorem block_extend_zero {χ : M.Num→Prop} {t : M.Num} (hb:Block M χ t t) (hx:¬χ t) :
    Block M χ (suc M t) (suc M t) := by
  refine ⟨le_refl F _,?_⟩
  intro i hi
  have hNo:¬M.le (suc M t) i := fun h=>hi.2 (F.B7 _ _ hi.1 h)
  have hBit:¬χ i := by
    rcases earlier_or_last F B S _ _ hi with hi'|rfl
    · intro h
      exact hi'.2 (F.B7 _ _ hi'.1 ((hb.2 i hi').mp h))
    · exact hx
  exact ⟨fun h=>False.elim (hBit h),fun h=>False.elim (hNo h)⟩

theorem block_restrict {χ : M.Num→Prop} {t c : M.Num} (hc:Block M χ (suc M t) c) :
    (M.le c t∧Block M χ t c)∨(c=suc M t∧Block M χ t t) := by
  rcases (le_suc_split F c t).mp hc.1 with h|he
  · refine Or.inl ⟨h,h,?_⟩
    intro i hi
    exact hc.2 _ (strict_le_trans F B S _ _ _ hi (F.B8 _ _))
  · subst c
    refine Or.inr ⟨rfl,le_refl F _,?_⟩
    intro i hi
    have hi':=strict_le_trans F B S _ _ _ hi (F.B8 t M.one)
    exact ⟨fun h=>False.elim (hi'.2 (F.B7 _ _ hi'.1 ((hc.2 i hi').mp h))),
      fun h=>False.elim (hi.2 (F.B7 _ _ hi.1 h))⟩

theorem block_invalid_next {χ : M.Num→Prop} {t : M.Num}
    (h:¬∃ c,Block M χ t c) : ¬∃ c,Block M χ (suc M t) c := by
  rintro ⟨c,hc⟩
  rcases block_restrict F B S hc with ⟨_,hc'⟩|⟨_,hc'⟩
  · exact h ⟨c,hc'⟩
  · exact h ⟨t,hc'⟩

theorem block_zero_after_one {χ : M.Num→Prop} {t b : M.Num}
    (hb:Block M χ t b) (hbt:strict M b t) (hx:¬χ t) :
    ¬∃ c,Block M χ (suc M t) c := by
  rintro ⟨c,hc⟩
  rcases block_restrict F B S hc with ⟨hct,hc'⟩|⟨he,hc'⟩
  · exact hx ((hc.2 t ((F.B11 _ _).mp (le_refl F _))).mpr hct)
  · exact hbt.2 (block_unique F B S hb hc')

theorem parser_preserves {χ : M.Num→Prop} {h t b c : M.Num}
    (ht:strict M t h) (hInv:ParserInv M χ h t b) (hStep:ParserStep M h t b c (χ t)) :
    ParserInv M χ h (suc M t) c := by
  rcases hInv with hB|⟨he,hNo⟩
  · rcases hStep with ⟨_,he,h|h⟩|⟨hbt,h|h⟩|⟨htb,_⟩
    · rw [h.2];exact Or.inl (block_extend_one F B S hB h.1)
    · rw [h.2];subst b;exact Or.inl (block_extend_zero F B S hB h.1)
    · rw [h.2];exact Or.inl (block_extend_one F B S hB h.1)
    · exact Or.inr ⟨h.2,block_zero_after_one F B S hB hbt h.1⟩
    · exact False.elim (htb.2 (F.B7 _ _ htb.1 hB.1))
  · have htb:strict M t b := by
      rw [he];exact (F.B11 _ _).mp ht.1
    rcases hStep with ⟨_,h,_⟩|⟨h,_⟩|⟨_,h⟩
    · exact False.elim (htb.2 h.symm)
    · exact False.elim (htb.2 (F.B7 _ _ htb.1 h.1))
    · exact Or.inr ⟨h,block_invalid_next F B S hNo⟩

theorem block_correct_eq {χ : M.Num→Prop} {h t b : M.Num}
    (ht:M.le t h) (H:ParserInv M χ h t b) :
    ((M.le b h∧t=M.add b b)↔∃ a,Block M χ t a∧t=M.add a a) := by
  rcases H with H|⟨he,hNo⟩
  · constructor
    · intro hb;exact ⟨b,H,hb.2⟩
    · rintro ⟨a,ha,he⟩
      have hh:=block_unique F B S H ha
      subst a;exact ⟨le_trans F B S _ _ _ H.1 ht,he⟩
  · constructor
    · intro hb
      rw [he] at hb
      exact False.elim (not_suc_le_self F h hb.1)
    · rintro ⟨a,ha,_⟩
      exact False.elim (hNo ⟨a,ha⟩)

#print axioms block_unique
#print axioms block_zero
#print axioms earlier_or_last
#print axioms block_extend_one
#print axioms block_extend_zero
#print axioms block_restrict
#print axioms block_invalid_next
#print axioms block_zero_after_one
#print axioms parser_preserves
#print axioms block_correct_eq
end
end PaperI.RelDFA
