import PaperIPumpingRaw1074

namespace ATG.PaperIPumpingRawExact1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingFields1074 ATG.PaperIPumpingRaw1074
open ATGPaperIIICNBarePow

def RawSem (M : Model) (D G : M.Str) (J q w : M.Num) : Prop :=
  ∀ i,M.bit i G↔(strict M i q ∨ i=startM M q w (rows M J) ∨
    ∃ r,strict M r (rows M J) ∧ RawRow M D J q w i r)

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem relative_pos (w f t : M.Num) :
    strict M M.zero (M.add M.one (M.add (M.mul f w) t)) :=
  strict_le_trans A HV ss _ _ _ (one_positive A HV ss) (A.B8 _ _)

theorem q_before_base (q : M.Num) : strict M q (M.add q (twoM M)) := by
  have h2 : strict M M.zero (twoM M) := strict_le_trans A HV ss _ _ _
    (one_positive A HV ss) (A.B8 _ _)
  have h := add_strict_left A HV ss _ _ q h2
  rwa [A.B3] at h

theorem raw_local (D G : M.Str) (J q w r d : M.Num)
    (H : RawSem M D G J q w) (hr : strict M r (rows M J))
    (hd : strict M d (strideM M w)) :
    M.bit (rawPos M q w r d) G ↔ RawRow M D J q w (rawPos M q w r d) r := by
  rw [H]
  constructor
  · rintro (h|h|⟨r',hr',hR⟩)
    · have hh := strict_le_trans A HV ss _ _ _ (q_before_base A HV ss q)
        (rawPos_after_header A HV ss q w r d)
      exact False.elim (hh.2 (A.B7 _ _ hh.1 h.1))
    · exact False.elim ((rawPos_before A HV ss q w r (rows M J) d hr hd).2 h)
    · obtain ⟨he,hT⟩|⟨f,hf,t,ht,he,hF⟩ := hR
      · have he' : rawPos M q w r d=rawPos M q w r' M.zero := by rw [he,rawPos,A.B3]
        have hR := (rawPos_unique A HV ss q w r r' d M.zero hd (stride_pos A HV ss w) he').1
        exact hR.symm ▸ (Or.inl ⟨he,hT⟩ : RawRow M D J q w (rawPos M q w r d) r')
      · rw [offset_plus A HV ss] at he
        have hR := (rawPos_unique A HV ss q w r r' d _ hd (slot_inside A HV ss w f t hf ht.1) he).1
        refine hR.symm ▸ (Or.inr ⟨f,hf,t,ht,?_,hF⟩ : RawRow M D J q w (rawPos M q w r d) r')
        rwa [offset_plus A HV ss]
  · intro h
    exact Or.inr (Or.inr ⟨r,hr,h⟩)

theorem raw_tag (D G : M.Str) (J q w r a b g : M.Num)
    (hJ : M.le M.one J) (H : RawSem M D G J q w) (hr : strict M r (rows M J))
    (hd : Data M J r a b g) :
    M.bit (startM M q w r) G↔g=M.one := by
  have he : rawPos M q w r M.zero=startM M q w r := by simp [rawPos,A.B3]
  rw [←he,raw_local A HV ss D G J q w r M.zero H hr (stride_pos A HV ss w)]
  constructor
  · rintro (⟨_,a',b',hd'⟩|⟨f,hf,t,ht,h,hF⟩)
    · exact (data_unique A HV ss J r a b g a' b' M.one hJ hd hd').2.2
    · rw [offset_plus A HV ss] at h
      have hh := (rawPos_unique A HV ss q w r r M.zero _ (stride_pos A HV ss w)
        (slot_inside A HV ss w f t hf ht.1) h).2
      exact False.elim ((relative_pos A HV ss w f t).2 hh)
  · intro hg
    exact Or.inl ⟨he,a,b,hg ▸ hd⟩

theorem end_slot (w : M.Num) :
    strict M (M.add M.one (M.mul (threeM M) w)) (strideM M w) := by
  unfold strideM twoM
  have h := add_strict_left A HV ss M.one (M.add M.one M.one) (M.mul (threeM M) w)
    ((A.B11 _ _).mp (le_refl A _))
  rwa [add_comm A HV ss (M.mul (threeM M) w) M.one] at h

theorem field_rel_strict (w f t : M.Num) (hf : M.le f (twoM M)) (ht : strict M t w) :
    strict M (M.add M.one (M.add (M.mul f w) t)) (M.add M.one (M.mul (threeM M) w)) := by
  have h:=add_strict_left A HV ss t w (M.mul f w) ht
  have h2 := offset_inside A HV ss M.zero w M.zero f w hf (le_refl A _)
  exact add_strict_left A HV ss _ _ _ (strict_le_trans A HV ss _ _ _ h h2)

theorem raw_end_false (D G : M.Str) (J q w r : M.Num)
    (H : RawSem M D G J q w) (hr : strict M r (rows M J)) :
    ¬M.bit (endM M q w r) G := by
  have he : endM M q w r=rawPos M q w r (M.add M.one (M.mul (threeM M) w)) := by
    simp [endM,offsetM,rawPos,suc,add_assoc A HV ss]
  rw [he,raw_local A HV ss D G J q w r _ H hr (end_slot A HV ss w)]
  rintro (⟨h,_⟩|⟨f,hf,t,ht,h,_⟩)
  · rw [←show rawPos M q w r M.zero=startM M q w r by simp [rawPos,A.B3]] at h
    have hh := (rawPos_unique A HV ss q w r r _ M.zero (end_slot A HV ss w) (stride_pos A HV ss w) h).2
    have hpos := strict_le_trans A HV ss _ _ _ (one_positive A HV ss) (A.B8 M.one (M.mul (threeM M) w))
    exact hpos.2 hh.symm
  · rw [offset_plus A HV ss] at h
    have hh := (rawPos_unique A HV ss q w r r _ _ (end_slot A HV ss w)
      (slot_inside A HV ss w f t hf ht.1) h).2
    exact (field_rel_strict A HV ss w f t hf ht).2 hh.symm

theorem raw_field (D G : M.Str) (J q w r f t : M.Num)
    (H : RawSem M D G J q w) (hr : strict M r (rows M J))
    (hf : M.le f (twoM M)) (ht : strict M t w) :
    M.bit (M.add (offsetM M q w r f) t) G↔FieldBits M D q w r f t := by
  rw [offset_plus A HV ss,raw_local A HV ss D G J q w r _ H hr (slot_inside A HV ss _ _ _ hf ht.1)]
  constructor
  · rintro (⟨h,_⟩|⟨f',hf',t',ht',h,hF⟩)
    · rw [←show rawPos M q w r M.zero=startM M q w r by simp [rawPos,A.B3]] at h
      have hh := (rawPos_unique A HV ss q w r r _ M.zero (slot_inside A HV ss w f t hf ht.1)
        (stride_pos A HV ss w) h).2
      exact False.elim ((relative_pos A HV ss w f t).2 hh.symm)
    · rw [offset_plus A HV ss] at h
      have hh := (rawPos_unique A HV ss q w r r _ _ (slot_inside A HV ss w f t hf ht.1)
        (slot_inside A HV ss w f' t' hf' ht'.1) h).2
      obtain ⟨rfl,rfl⟩ := rect_unique_general A HV ss f f' t t' w ht ht'
        (add_cancel_left A HV ss _ _ _ hh)
      exact hF
  · intro h
    exact Or.inr ⟨f,hf,t,ht,(offset_plus A HV ss _ _ _ _ _).symm,h⟩

theorem header_false (D G : M.Str) (J q w i : M.Num) (H : RawSem M D G J q w)
    (hi : M.le q i) (hi' : strict M i (M.add q (twoM M))) : ¬M.bit i G := by
  rw [H]
  rintro (hq|he|⟨r,hr,hR⟩)
  · exact hq.2 (A.B7 _ _ hq.1 hi)
  · have hh := A.B8 (M.add q (twoM M)) (M.mul (rows M J) (strideM M w))
    rw [he] at hi'
    exact hi'.2 (A.B7 _ _ hi'.1 hh)
  · rcases hR with ⟨he,_⟩|⟨f,hf,t,ht,he,_⟩
    · have hh := A.B8 (M.add q (twoM M)) (M.mul r (strideM M w))
      rw [he] at hi'
      exact hi'.2 (A.B7 _ _ hi'.1 hh)
    · rw [offset_plus A HV ss] at he
      have hh:=rawPos_after_header A HV ss q w r (M.add M.one (M.add (M.mul f w) t))
      rw [he] at hi'
      exact hi'.2 (A.B7 _ _ hi'.1 hh)

#print axioms relative_pos
#print axioms q_before_base
#print axioms raw_local
#print axioms raw_tag
#print axioms end_slot
#print axioms field_rel_strict
#print axioms raw_end_false
#print axioms raw_field
#print axioms header_false
end ATG.PaperIPumpingRawExact1074
