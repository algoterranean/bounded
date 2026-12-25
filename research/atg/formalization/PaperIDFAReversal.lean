import PaperIDFAInjectionRun
import PaperIDFASentences
import StandardV0
import Mathlib.Data.Fintype.Card

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith
open ATG.StandardV0
noncomputable section
set_option maxHeartbeats 4000000

/-- Exact model-theoretic reversal of the closed literal sentences in bare V0.
The custom proof calculus completeness theorem is not used. -/
theorem literal_nfin_iff_php (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) : Holds M n s NFinFormula↔Holds M n s PHPFormula := by
  rw [nfin_sentence_sem,php_sentence_sem]
  exact nfin_iff_php (basic_facts M B s) B s

theorem wfin_implies_nfin (M : Model) (B : Satisfies M V0.Axiom) :
    WFin M→NFin M := by
  intro hW hN
  obtain ⟨m,s,D0,D1,A,hValid,hAll⟩:=hN
  obtain ⟨a,b,H,ha,hb,hH,hErr⟩:=hW m s D0 D1 A hValid
  obtain ⟨K,hK,hCorrect⟩:=hAll a b ha hb
  apply hErr
  rw [acceptance_unique (basic_facts M B (fun _=>A)) B hValid hH hK]
  exact hCorrect

theorem literal_wfin_implies_php (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) :
    Holds M n s WFinFormula→Holds M n s PHPFormula := by
  rw [wfin_sentence_sem,←literal_nfin_iff_php M B n s,nfin_sentence_sem]
  exact wfin_implies_nfin M B

theorem standard_php : PHP stdCanonical := by
  classical
  intro m Z h
  change Nat at m
  have hh : ∀ i : Fin (m+1),∃ r : Fin m,row stdCanonical m i.val r.val Z := by
    intro i
    obtain ⟨r,hr,hb,_⟩:=h i.val (by change i.val≤m;omega)
    change Nat at r
    have hr' : r<m := Nat.lt_of_le_of_ne hr.1 hr.2
    exact ⟨⟨r,hr'⟩,hb⟩
  let f : Fin (m+1)→Fin m := fun i=>Classical.choose (hh i)
  have hb (i : Fin (m+1)) : row stdCanonical m i.val (f i).val Z := Classical.choose_spec (hh i)
  have hn : ¬Function.Injective f := by
    intro hf
    have hc:=Fintype.card_le_of_injective f hf
    simp at hc
  obtain ⟨i,j,he,hn⟩:=Function.not_injective_iff.mp hn
  have hi:i.val≤m := by omega
  have hj:j.val≤m := by omega
  have hr:strict stdCanonical (f i).val m := ⟨(f i).isLt.le,(f i).isLt.ne⟩
  have hne:i.val≠j.val := fun h=>hn (Fin.ext h)
  have hbj : row stdCanonical m j.val (f i).val Z := he ▸ hb j
  rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
  · exact ⟨i.val,j.val,(f i).val,hi,hj,⟨hlt.le,hlt.ne⟩,hr,hb i,hbj⟩
  · exact ⟨j.val,i.val,(f i).val,hj,hi,⟨hlt.le,hlt.ne⟩,hr,hbj,hb i⟩

theorem standard_literal_nfin (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s NFinFormula := by
  rw [literal_nfin_iff_php stdCanonical std_satisfies_V0,php_sentence_sem]
  exact standard_php

#print axioms literal_nfin_iff_php
#print axioms wfin_implies_nfin
#print axioms literal_wfin_implies_php
#print axioms standard_php
#print axioms standard_literal_nfin
end
end PaperI.RelDFA
