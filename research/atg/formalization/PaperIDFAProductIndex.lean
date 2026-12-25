import PaperIDFALayer

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

def pWidth (M : Model) (h : M.Num) : M.Num := suc M (suc M h)
def pArea (M : Model) (h : M.Num) : M.Num := M.mul (suc M h) (pWidth M h)
def pSize (M : Model) (m h : M.Num) : M.Num := suc M (M.mul (pArea M h) m)
def pIndex (M : Model) (m h t b r : M.Num) : M.Num :=
  node M m (M.add (M.mul t (pWidth M h)) b) r

def pWidthF (h : E) : E := succ (succ h)
def pAreaF (h : E) : E := mul (succ h) (pWidthF h)
def pSizeF (m h : E) : E := succ (mul (pAreaF h) m)
def pIndexF (m h t b r : E) : E := nodeF m (addr (pWidthF h) t b) r

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem p_bound (m h t b r : M.Num) (ht : M.le t h) (hb : M.le b (suc M h)) (hr : strict M r m) :
    strict M (pIndex M m h t b r) (pSize M m h) := by
  have hI:=rect_inside_general F B S t h b (pWidth M h) ht ((F.B11 _ _).mp hb)
  have hJ:=rect_lt_prod F B S (pArea M h) m _ _ hI hr
  exact ⟨suc_le_suc F _ _ hJ.1,fun he=>hJ.2 (F.B2 _ _ he)⟩

theorem p_nonzero (m h t b r : M.Num) : pIndex M m h t b r≠M.zero := F.B1 _

theorem p_unique (m h t b r t' b' r' : M.Num)
    (hb : M.le b (suc M h)) (hb' : M.le b' (suc M h))
    (hr : strict M r m) (hr' : strict M r' m)
    (he : pIndex M m h t b r=pIndex M m h t' b' r') :
    t=t'∧b=b'∧r=r' := by
  obtain ⟨hI,hR⟩:=node_unique F B S _ _ _ _ _ hr hr' he
  obtain ⟨hT,hB⟩:=rect_unique_general F B S _ _ _ _ (pWidth M h) ((F.B11 _ _).mp hb) ((F.B11 _ _).mp hb') hI
  exact ⟨hT,hB,hR⟩

theorem p_cover (m h u : M.Num) (hm : strict M M.zero m) (hu : strict M u (pSize M m h)) :
    u=M.zero∨∃ t b r,M.le t h∧M.le b (suc M h)∧strict M r m∧u=pIndex M m h t b r := by
  by_cases hz:u=M.zero
  · exact Or.inl hz
  · obtain ⟨v,_,hv⟩:=F.B12 u hz
    have hV : strict M v (M.mul (pArea M h) m) := by
      have hh:=hu
      rw [←hv] at hh
      exact ⟨le_of_suc_le_suc F _ _ hh.1,fun he=>hh.2 (congrArg (suc M) he)⟩
    obtain ⟨i,r,hi,hr,he⟩:=rect_cover F B S _ _ _ hm hV
    obtain ⟨t,b,ht,hb,hI⟩:=rect_cover F B S (suc M h) (pWidth M h) i
      ⟨F.B9 _,(F.B1 _).symm⟩ hi
    refine Or.inr ⟨t,b,r,(F.B11 _ _).mpr ht,(F.B11 _ _).mpr hb,hr,?_⟩
    rw [←hv,he,hI]
    rfl

/-- First-one position b, or invalid sentinel h+1. b=t means still all-zero.
This equivalent finite-promise checker avoids a separate parser digit. -/
def ParserStep (M : Model) (h t b c : M.Num) (oneBit : Prop) : Prop :=
  (M.le t b∧b=t∧((oneBit∧c=b)∨(¬oneBit∧c=suc M t)))∨
  (strict M b t∧((oneBit∧c=b)∨(¬oneBit∧c=suc M h)))∨
  (strict M t b∧c=suc M h)

def parserStepF (h t b c : E) (oneBit : P) : P :=
  NativeFormula.or
    (NativeFormula.and (le t b) (NativeFormula.and (eq b t)
      (NativeFormula.or (NativeFormula.and oneBit (eq c b))
        (NativeFormula.and (NativeFormula.not oneBit) (eq c (succ t))))))
    (NativeFormula.or (NativeFormula.and (lt b t)
      (NativeFormula.or (NativeFormula.and oneBit (eq c b))
        (NativeFormula.and (NativeFormula.not oneBit) (eq c (succ h)))))
      (NativeFormula.and (lt t b) (eq c (succ h))))

theorem parser_step_total (h t b : M.Num) (ht : strict M t h) (hb : M.le b (suc M h)) (v : Prop) :
    ∃ c,M.le c (suc M h)∧ParserStep M h t b c v∧
      ∀ c',M.le c' (suc M h)→ParserStep M h t b c' v→c'=c := by
  classical
  by_cases he:t=b
  · subst b
    by_cases hv:v
    · refine ⟨t,hb,Or.inl ⟨le_refl F _,rfl,Or.inl ⟨hv,rfl⟩⟩,?_⟩
      intro c _ hc
      rcases hc with ⟨_,_,h|h⟩|⟨h,_⟩|⟨h,_⟩
      · exact h.2
      · exact False.elim (h.1 hv)
      · exact False.elim (h.2 rfl)
      · exact False.elim (h.2 rfl)
    · refine ⟨suc M t,suc_le_suc F _ _ ht.1,Or.inl ⟨le_refl F _,rfl,Or.inr ⟨hv,rfl⟩⟩,?_⟩
      intro c _ hc
      rcases hc with ⟨_,_,h|h⟩|⟨h,_⟩|⟨h,_⟩
      · exact False.elim (hv h.1)
      · exact h.2
      · exact False.elim (h.2 rfl)
      · exact False.elim (h.2 rfl)
  · rcases F.B10 b t with hb'|ht'
    · have hs:strict M b t := ⟨hb',Ne.symm he⟩
      by_cases hv:v
      · refine ⟨b,hb,Or.inr (Or.inl ⟨hs,Or.inl ⟨hv,rfl⟩⟩),?_⟩
        intro c _ hc
        rcases hc with ⟨_,h,_⟩|⟨_,h|h⟩|⟨h,_⟩
        · exact False.elim (he h.symm)
        · exact h.2
        · exact False.elim (h.1 hv)
        · exact False.elim (he (F.B7 _ _ h.1 hb'))
      · refine ⟨suc M h,le_refl F _,Or.inr (Or.inl ⟨hs,Or.inr ⟨hv,rfl⟩⟩),?_⟩
        intro c _ hc
        rcases hc with ⟨_,h,_⟩|⟨_,h|h⟩|⟨h,_⟩
        · exact False.elim (he h.symm)
        · exact False.elim (hv h.1)
        · exact h.2
        · exact False.elim (he (F.B7 _ _ h.1 hb'))
    · refine ⟨suc M h,le_refl F _,Or.inr (Or.inr ⟨⟨ht',he⟩,rfl⟩),?_⟩
      intro c _ hc
      rcases hc with ⟨_,h,_⟩|⟨h,_⟩|⟨_,h⟩
      · exact False.elim (he h.symm)
      · exact False.elim (he (F.B7 _ _ ht' h.1))
      · exact h

#print axioms p_bound
#print axioms p_nonzero
#print axioms p_unique
#print axioms p_cover
#print axioms parser_step_total
end
end PaperI.RelDFA
