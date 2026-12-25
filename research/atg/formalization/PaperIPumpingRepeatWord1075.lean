import PaperIPumpingRepeatBlocks1075

/-! Exact pumped marked word in arbitrary V0, with every bit at each
copy literally taken from its unique source address. No parse copy
assumption is hidden in this string construction. -/
namespace ATG.PaperIPumpingRepeatWord1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarClosed
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIBitGuardModel
open ATGPaperIIICNBarePow
open ATG.PaperIPumpingRepeatSelector1075 ATG.PaperIPumpingRepeatBlocks1075
open ATG.PaperIPumpingLiteral1072
set_option maxHeartbeats 1500000
variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem mapped_range (k u v x y z p i:M.Num)(h:Mapped M k u v x y z p i):
    strict M p (RepLength M k u v x y z) := by
  obtain ⟨b,hb,hAt⟩:=h
  have hlt:=at_upper A HV ss b p i hAt
  have he : M.le (endAt M b) (RepLength M k u v x y z) := by
    simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;>
      simp only [endAt,RepLength,one_mul A HV ss,zero_add A HV ss]
    · exact le_trans A HV ss _ _ _ (A.B8 _ _) (le_trans A HV ss _ _ _ (A.B8 _ _)
        (le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)))
    · exact le_trans A HV ss _ _ _ (A.B8 _ _) (le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _))
    · exact le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)
    · exact A.B8 _ _
    · exact le_refl A _
  exact strict_le_trans A HV ss _ _ _ hlt he

theorem desired_iff_mapped (k u v x y z p:M.Num)(F:M.Str):
    Desired M k u v x y z p F ↔ p=RepLength M k u v x y z ∨
      ∃ i,Mapped M k u v x y z p i ∧ M.bit i F := by
  constructor
  · intro h
    unfold Desired at h
    rcases h with h|⟨hp,hbit⟩|⟨j,_,t,_,hj,ht,he,hbit⟩|⟨t,_,ht,he,hbit⟩|
      ⟨j,_,t,_,hj,ht,he,hbit⟩|⟨t,_,ht,he,hbit⟩
    · exact Or.inl h
    · refine Or.inr ⟨p,⟨⟨M.zero,M.zero,u,M.one⟩,by simp [blocks],?_⟩,hbit⟩
      exact (at_single A HV ss _ _ _ _ _).mpr ⟨p,hp,by rw [zero_add A HV ss],by rw [zero_add A HV ss]⟩
    · exact Or.inr ⟨M.add u t,⟨⟨u,u,v,k⟩,by simp [blocks],j,hj,t,ht,he,rfl⟩,hbit⟩
    · refine Or.inr ⟨M.add (M.add u v) t,⟨⟨M.add u (M.mul k v),M.add u v,x,M.one⟩,
        by simp [blocks],?_⟩,hbit⟩
      exact (at_single A HV ss _ _ _ _ _).mpr ⟨t,ht,he,rfl⟩
    · exact Or.inr ⟨M.add (M.add (M.add u v) x) t,⟨
        ⟨M.add (M.add u (M.mul k v)) x,M.add (M.add u v) x,y,k⟩,by simp [blocks],j,hj,t,ht,he,rfl⟩,hbit⟩
    · refine Or.inr ⟨M.add (M.add (M.add (M.add u v) x) y) t,⟨
        ⟨M.add (M.add (M.add u (M.mul k v)) x) (M.mul k y),M.add (M.add (M.add u v) x) y,z,M.one⟩,
        by simp [blocks],?_⟩,hbit⟩
      exact (at_single A HV ss _ _ _ _ _).mpr ⟨t,ht,he,rfl⟩
  · rintro (h|⟨i,⟨b,hb,ha⟩,hbit⟩)
    · exact Or.inl h
    · simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl|rfl
      · obtain ⟨t,ht,he,hi⟩:=(at_single A HV ss _ _ _ _ _).mp ha
        rw [zero_add A HV ss] at he hi
        exact Or.inr (Or.inl ⟨he.symm ▸ ht,by rwa [hi,←he] at hbit⟩)
      · obtain ⟨j,hj,t,ht,he,hi⟩:=ha
        exact Or.inr (Or.inr (Or.inl ⟨j,hj.1,t,ht.1,hj,ht,he,hi ▸ hbit⟩))
      · obtain ⟨t,ht,he,hi⟩:=(at_single A HV ss _ _ _ _ _).mp ha
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t,ht.1,ht,he,hi ▸ hbit⟩)))
      · obtain ⟨j,hj,t,ht,he,hi⟩:=ha
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hj.1,t,ht.1,hj,ht,he,hi ▸ hbit⟩))))
      · obtain ⟨t,ht,he,hi⟩:=(at_single A HV ss _ _ _ _ _).mp ha
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t,ht.1,ht,he,hi ▸ hbit⟩))))

theorem mapped_bit (k u v x y z p i:M.Num)(F W:M.Str)
    (hW : ∀ a,strict M a (suc M (RepLength M k u v x y z)) →
      (M.bit a W↔Desired M k u v x y z a F))
    (hm : Mapped M k u v x y z p i) :
    M.bit p W↔M.bit i F := by
  have hlt:=mapped_range A HV ss k u v x y z p i hm
  have hle:=strict_le_trans A HV ss _ _ _ hlt (le_suc A _ _ (le_refl A _))
  rw [hW p hle,desired_iff_mapped A HV ss]
  constructor
  · rintro (h|⟨i',hm',hb⟩)
    · exact False.elim (hlt.2 h)
    · rw [mapped_unique A HV ss k u v x y z p i i' hm hm'];exact hb
  · intro h;exact Or.inr ⟨i,hm,h⟩

theorem actual_repeat_word (k u v x y z:M.Num)(F:M.Str) :
    ∃ W:M.Str,Marked M (RepLength M k u v x y z) W ∧
      Repeat M (RepLength M k u v x y z) k u v x y z F W := by
  obtain ⟨W,hw,hW⟩:=desired_word M HV ss k u v x y z F
  refine ⟨W,hw,rfl,?_,?_,?_,?_,?_⟩
  · intro i hi
    apply mapped_bit A HV ss k u v x y z i i F W hW
    refine ⟨⟨M.zero,M.zero,u,M.one⟩,by simp [blocks],?_⟩
    exact (at_single A HV ss _ _ _ _ _).mpr ⟨i,hi,by rw [zero_add A HV ss],by rw [zero_add A HV ss]⟩
  · intro j hj i hi
    apply mapped_bit A HV ss k u v x y z _ _ F W hW
    exact ⟨⟨u,u,v,k⟩,by simp [blocks],j,hj,i,hi,rfl,rfl⟩
  · intro i hi
    apply mapped_bit A HV ss k u v x y z _ _ F W hW
    refine ⟨⟨M.add u (M.mul k v),M.add u v,x,M.one⟩,by simp [blocks],?_⟩
    exact (at_single A HV ss _ _ _ _ _).mpr ⟨i,hi,rfl,rfl⟩
  · intro j hj i hi
    apply mapped_bit A HV ss k u v x y z _ _ F W hW
    exact ⟨⟨M.add (M.add u (M.mul k v)) x,M.add (M.add u v) x,y,k⟩,by simp [blocks],j,hj,i,hi,rfl,rfl⟩
  · intro i hi
    apply mapped_bit A HV ss k u v x y z _ _ F W hW
    refine ⟨⟨M.add (M.add (M.add u (M.mul k v)) x) (M.mul k y),M.add (M.add (M.add u v) x) y,z,M.one⟩,
      by simp [blocks],?_⟩
    exact (at_single A HV ss _ _ _ _ _).mpr ⟨i,hi,rfl,rfl⟩

#print axioms mapped_range
#print axioms desired_iff_mapped
#print axioms mapped_bit
#print axioms actual_repeat_word
end ATG.PaperIPumpingRepeatWord1075
