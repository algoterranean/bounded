import PaperIIINativeFieldTruth

namespace ATGPaperIIINativeShapePreserve
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan ATGPaperIIINativeFieldFormula
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativeFieldExact
open ATGPaperIIINativeIteration
set_option linter.unusedSimpArgs false

theorem tape_cases (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (j : M.Num) (h : strict M j (nv M 2)) : j=M.zero∨j=M.one := by
  let BF:=basic_facts M HV s
  obtain ⟨k,hk,rfl⟩ := numeral_strict_exhaust BF j 2 h
  have he:k=0∨k=1 := by omega
  rcases he with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (nv_one BF HV s)

theorem init_shape (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T : M.Num) (P : M.Num→Prop)
    (H : ∀ f,Well M q n T f→(P (addr M q n T f) ↔ nativeInitTruth M q n T (addr M q n T f))) :
    LocalShape M q n T M.zero P := by
  let BF:=basic_facts M HV s
  have hZero : M.le M.zero M.one := BF.B9 _
  have hI (f : Field M) (hf : Well M q n T f) :
      nativeInitTruth M q n T (addr M q n T f) ↔
      f=.state M.zero ∨ f=.input M.zero ∨ f=.head M.zero M.zero ∨ f=.head M.one M.zero ∨ f=.outLen M.zero := by
    constructor
    · intro h
      rcases h with h|h|h|h|h
      · exact Or.inl (field_injective BF HV s q n T f (.state M.zero) hf (BF.B9 _) h)
      · exact Or.inr (Or.inl (field_injective BF HV s q n T f (.input M.zero) hf (BF.B9 _) h))
      · exact Or.inr (Or.inr (Or.inl (field_injective BF HV s q n T f (.head M.zero M.zero) hf ⟨BF.B9 _,BF.B9 _⟩ h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (field_injective BF HV s q n T f (.head M.one M.zero) hf ⟨le_refl BF _,BF.B9 _⟩ h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (field_injective BF HV s q n T f (.outLen M.zero) hf (BF.B9 _) h))))
    · intro h
      rcases h with rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have hA (f : Field M) (hf : Well M q n T f) := (H f hf).trans (hI f hf)
  refine ⟨⟨M.zero,BF.B9 _,?_⟩,⟨M.zero,BF.B9 _,?_⟩,?_,⟨M.zero,BF.B9 _,⟨BF.B9 _,?_⟩,?_⟩⟩
  · intro j hj; rw [zero_add BF HV s]; simpa [addr] using hA (.state j) hj
  · intro j hj; simpa [addr,inCol] using hA (.input j) hj
  · intro j hj
    have ht : M.le j M.one := by rw [← nv_one BF HV s]; exact (BF.B11 _ _).mpr hj
    refine ⟨⟨M.zero,BF.B9 _,BF.B9 _,?_⟩,?_⟩
    · intro a ha
      rw [head_add BF HV s]
      have HH := hA (.head j a) ⟨ht,ha⟩
      have hn := (oneDistinct BF HV s).1
      rcases tape_cases M HV s j hj with rfl|rfl <;> simpa [addr,hn,Ne.symm hn] using HH
    · intro x hx
      refine ⟨M.zero,BF.B9 _,Or.inl ⟨rfl,?_,?_⟩⟩
      · have HH := hA (.cell j x M.zero) ⟨ht,hx,BF.B9 _⟩
        simpa [addr,BF.B3] using HH
      · have HH := hA (.cell j x M.one) ⟨ht,hx,le_refl BF _⟩
        simpa [addr] using HH
  · intro j hj; simpa [addr,outLenCol] using hA (.outLen j) hj
  · intro j hj _; simpa [addr] using hA (.outBit j) hj

theorem shape_next (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (C : Code) (q n T i : M.Num) (hq : q=nv M C.q) (hi : strict M i T)
    (Old New : M.Num→Prop) (S : Selector M) (P : Plan M)
    (old_shape : LocalShape M q n T i Old)
    (hPb : PlanBounds M C n i P) (hPlan : PlanFor M C n S P)
    (H : ∀ f,Well M q n T f→(New (addr M q n T f) ↔ FieldTruth M q n T S P Old f)) :
    LocalShape M q n T (suc M i) New := by
  let BF:=basic_facts M HV s
  obtain ⟨⟨hd,hw0,hw1,hia,hm0,hm1,hem⟩,hh,h0,h1,hl⟩ := hPb
  have hd' : M.le P.rule.dest (suc M q) := by rw [hq,← nv_suc]; exact hd
  have hi' := suc_le_of_strict BF _ _ hi
  have h0T := le_trans BF HV s _ _ _ h0 hi'
  have h1T := le_trans BF HV s _ _ _ h1 hi'
  have hlT := le_trans BF HV s _ _ _ hl hi'
  obtain ⟨_,_,_,_,hE⟩ := hPlan
  obtain ⟨_,_,old_work,_⟩ := old_shape
  refine ⟨⟨P.rule.dest,hd',?_⟩,⟨P.h,hh,?_⟩,?_,⟨P.l,hl,⟨hlT,?_⟩,?_⟩⟩
  · intro j hj; rw [zero_add BF HV s]; exact H (.state j) hj
  · intro j hj; exact H (.input j) hj
  · intro j hj
    have hOld := (old_work j hj).2
    rcases tape_cases M HV s j hj with rfl|rfl
    · refine ⟨⟨P.h0,h0,h0T,?_⟩,?_⟩
      · intro x hx; rw [head_add BF HV s]
        simpa [addr,FieldTruth,TapeHead] using H (.head M.zero x) ⟨BF.B9 _,hx⟩
      · intro x hx
        have H0 := H (.cell M.zero x M.zero) ⟨BF.B9 _,hx,BF.B9 _⟩
        have H1 := H (.cell M.zero x M.one) ⟨BF.B9 _,hx,le_refl BF _⟩
        have hn := oneDistinct BF HV s
        by_cases he:x=S.h0
        · refine ⟨P.rule.w0,hw0,(digit_pair_iff M HV s New _ _ hw0).mpr ⟨?_,?_⟩⟩
          · simpa [addr,BF.B3,FieldTruth,OldHead,Write,CellTruth,he,Ne.symm hn.1] using H0
          · simpa [addr,FieldTruth,OldHead,Write,CellTruth,he,hn.1] using H1
        · obtain ⟨a,ha,hPair⟩ := hOld x hx
          have HOld := (digit_pair_iff M HV s Old _ _ ha).mp hPair
          refine ⟨a,ha,(digit_pair_iff M HV s New _ _ ha).mpr ⟨?_,?_⟩⟩
          · exact (by simpa [addr,BF.B3,FieldTruth,OldHead,he] using H0 : New (cellCol M q n T M.zero x) ↔ _).trans HOld.1
          · exact (by simpa [addr,FieldTruth,OldHead,he] using H1 : New (suc M (cellCol M q n T M.zero x)) ↔ _).trans HOld.2
    · refine ⟨⟨P.h1,h1,h1T,?_⟩,?_⟩
      · intro x hx; rw [head_add BF HV s]
        simpa [addr,FieldTruth,TapeHead,(oneDistinct BF HV s).1] using H (.head M.one x) ⟨le_refl BF _,hx⟩
      · intro x hx
        have H0 := H (.cell M.one x M.zero) ⟨le_refl BF _,hx,BF.B9 _⟩
        have H1 := H (.cell M.one x M.one) ⟨le_refl BF _,hx,le_refl BF _⟩
        have hn := oneDistinct BF HV s
        by_cases he:x=S.h1
        · refine ⟨P.rule.w1,hw1,(digit_pair_iff M HV s New _ _ hw1).mpr ⟨?_,?_⟩⟩
          · simpa [addr,BF.B3,FieldTruth,OldHead,Write,CellTruth,he,Ne.symm hn.1,hn.1] using H0
          · simpa [addr,FieldTruth,OldHead,Write,CellTruth,he,hn.1] using H1
        · obtain ⟨a,ha,hPair⟩ := hOld x hx
          have HOld := (digit_pair_iff M HV s Old _ _ ha).mp hPair
          refine ⟨a,ha,(digit_pair_iff M HV s New _ _ ha).mpr ⟨?_,?_⟩⟩
          · exact (by simpa [addr,BF.B3,FieldTruth,OldHead,he,hn.1] using H0 : New (cellCol M q n T M.one x) ↔ _).trans HOld.1
          · exact (by simpa [addr,FieldTruth,OldHead,he,hn.1] using H1 : New (suc M (cellCol M q n T M.one x)) ↔ _).trans HOld.2
  · intro j hj; exact H (.outLen j) hj
  · intro j hj htail h
    have hf := (H (.outBit j) hj).mp h
    rcases hf with ⟨hlt,_⟩|⟨he,hem⟩
    · rcases hE with ⟨_,hL⟩|⟨_,hL⟩
      · rw [hL] at htail
        exact hlt.2 (BF.B7 _ _ hlt.1 htail)
      · rw [hL] at htail
        have ht := le_trans BF HV s _ _ _ (le_suc BF _ _ (le_refl BF _)) htail
        exact hlt.2 (BF.B7 _ _ hlt.1 ht)
    · rcases hE with ⟨h0,_⟩|⟨_,hL⟩
      · exact (oneDistinct BF HV s).2.1 (hem.symm.trans h0)
      · rw [hL,he] at htail
        exact not_suc_le_self BF _ htail

end ATGPaperIIINativeShapePreserve
#print axioms ATGPaperIIINativeShapePreserve.tape_cases
#print axioms ATGPaperIIINativeShapePreserve.init_shape
#print axioms ATGPaperIIINativeShapePreserve.shape_next
