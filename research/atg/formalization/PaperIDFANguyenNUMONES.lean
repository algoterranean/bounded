import PaperIDFAProofTransfer

/-! Nguyen thesis Definition 3.3, actual old-language NUMONES axiom.
The numeric seq graph is the already-verified exact Definition 2.20.
This proves the VTC0 side of thm:revdfa without using PHP as an axiom. -/
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def NgCount (M : Model) (h : M.Num) (X Y : M.Str) : Prop :=
  SeqRead M Y M.zero M.zero∧
    ∀ t,strict M t h→∃ u v,M.le u (M.length Y)∧M.le v (M.length Y)∧
      SeqRead M Y t u∧SeqRead M Y (suc M t) v∧
      (M.bit t X→v=suc M u)∧(¬M.bit t X→v=u)

def ngCountStepF (t : E) : P :=
  existsN (len 0) fun u=>existsN (len 0) fun v=>
    NativeFormula.and (seqReadF t u 0) (NativeFormula.and (seqReadF (succ t) v 0)
      (NativeFormula.and (imp (bit t 1) (eq v (succ u))) (imp (NativeFormula.not (bit t 1)) (eq v u))))

def ngCountF (h : E) : P := NativeFormula.and (seqReadF zero zero 0)
  (all h fun t=>imp (lt t h) (ngCountStepF t))

def ngCountFormula : Formula := ngCountF (free 0) 0

def NUMONESFormula : FullFormula := .allS (.allN (.someS (.bounded ngCountFormula)))

def VTC0Theory : Theory := fun p=>V0.Axiom p∨p=NUMONESFormula

theorem ng_count_step_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s (ngCountStepF (free 0) 0)↔
      ∃ u v,M.le u (M.length (s 0))∧M.le v (M.length (s 0))∧
        SeqRead M (s 0) (n 0) u∧SeqRead M (s 0) (suc M (n 0)) v∧
        (M.bit (n 0) (s 1)→v=suc M u)∧(¬M.bit (n 0) (s 1)→v=u) := by
  simp only [ngCountStepF,seqReadF,SeqRead,nBit,ngPairF,ngPair,ngBase,
    existsN,all,free,len,eq,lt,le,bit,add,mul,succ,one,imp,NativeFormula.and,NativeFormula.or,
    NativeFormula.not,Eval,evalTerm,push,suc,strict]
  constructor
  · rintro ⟨u,hu,v,hv,hU,hV,hE⟩
    refine ⟨u,v,hu,hv,?_,?_,hE⟩
    · rcases hU with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z hz=>hN z hz.1 hz⟩
      · exact Or.inr ⟨fun z hz=>hN z hz.1 hz,he⟩
    · rcases hV with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z hz=>hN z hz.1 hz⟩
      · exact Or.inr ⟨fun z hz=>hN z hz.1 hz,he⟩
  · rintro ⟨u,v,hu,hv,hU,hV,hE⟩
    refine ⟨u,hu,v,hv,?_,?_,hE⟩
    · rcases hU with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z _ hz=>hN z hz⟩
      · exact Or.inr ⟨fun z _ hz=>hN z hz,he⟩
    · rcases hV with ⟨hL,hB,hN⟩|⟨hN,he⟩
      · exact Or.inl ⟨hL,hB,fun z _ hz=>hN z hz⟩
      · exact Or.inr ⟨fun z _ hz=>hN z hz,he⟩

theorem ng_count_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s ngCountFormula↔NgCount M (n 0) (s 1) (s 0) := by
  change (Eval M (fun _=>M.zero) s seqFormula∧
    ∀ t,M.le t (n 0)→strict M t (n 0)→Eval M (push t n) s (ngCountStepF (free 0) 0))↔_
  rw [seq_formula_sem]
  simp only [ng_count_step_sem,push,NgCount]
  exact ⟨fun h=>⟨h.1,fun t ht=>h.2 t ht.1 ht⟩,fun h=>⟨h.1,fun t _ ht=>h.2 t ht⟩⟩

theorem numones_sem (M : Model) (n : NEnv M) (s : SEnv M) :
    Holds M n s NUMONESFormula↔∀ X h,∃ Y,NgCount M h X Y := by
  simp only [NUMONESFormula,Holds,ng_count_sem,push]

def countSeqBoundFormula : Formula := (existsN (free 0) fun u=>seqReadF (free 0) u 0) 0

theorem count_seq_bound_sem (M : Model) (t : M.Num) (Y : M.Str) :
    Eval M (fun _=>t) (fun _=>Y) countSeqBoundFormula↔
      ∃ u,M.le u t∧SeqRead M Y t u := by
  change (∃ u,M.le u t∧Eval M (pairEnv t u) (fun _=>Y) seqFormula)↔_
  simp only [seq_formula_sem,pairEnv,if_true,if_false,Nat.one_ne_zero]

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem ng_count_bound {h : M.Num} {X Y : M.Str} (N:NgCount M h X Y) :
    ∀ t,M.le t h→∃ u,M.le u t∧SeqRead M Y t u := by
  intro t ht
  have Hsem (i : M.Num) : Eval M (push i (fun _=>i)) (fun _=>Y) countSeqBoundFormula↔
      ∃ u,M.le u i∧SeqRead M Y i u := count_seq_bound_sem M i Y
  have H:=bounded_induction F B countSeqBoundFormula (fun _=>M.zero) (fun _=>Y) t
    (by exact (Hsem M.zero).mpr ⟨M.zero,le_refl F _,N.1⟩)
    (by
      intro i hi hP
      obtain ⟨u,v,hu,hv,hU,hV,hOne,hZero⟩:=N.2 i (strict_le_trans F B S _ _ _ hi ht)
      obtain ⟨w,hw,hW⟩:=(Hsem i).mp hP
      have he:=seq_read_unique F B S hU hW
      have huI:M.le u i:=he.symm ▸ hw
      apply (Hsem (suc M i)).mpr
      refine ⟨v,?_,hV⟩
      by_cases hBit:M.bit i X
      · rw [hOne hBit];exact suc_le_suc F _ _ huI
      · rw [hZero hBit];exact le_suc F _ _ huI)
  exact (Hsem t).mp H

theorem ng_count_to_rows {h : M.Num} {X Y : M.Str} (N:NgCount M h X Y) :
    ∃ C,CountRows M h X C := by
  obtain ⟨C,hL,hRows⟩:=rect_emit F B S (suc M h) (suc M h) (fun _=>h) (fun _=>Y) seqFormula
  have hEq : ∀ t u,M.le t h→strict M u (suc M h)→
      (row M (suc M h) t u C↔SeqRead M Y t u) := by
    intro t u ht hu
    rw [hRows _ _ ((F.B11 _ _).mp ht) hu,seq_formula_sem];rfl
  have hOH : ∀ t,M.le t h→OneHot M (suc M h) t C := by
    intro t ht
    obtain ⟨u,hu,hU⟩:=ng_count_bound F B S N t ht
    have hu':strict M u (suc M h):=(F.B11 _ _).mp (le_trans F B S _ _ _ hu ht)
    refine ⟨u,hu',(hEq _ _ ht hu').mpr hU,?_⟩
    intro v hv hV
    exact seq_read_unique F B S ((hEq _ _ ht hv).mp hV) hU
  refine ⟨C,hL,(hEq _ _ (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩).mpr N.1,hOH,?_,?_⟩
  · intro t u ht hu hU
    obtain ⟨v,hv,hV⟩:=ng_count_bound F B S N t ht
    have he:=seq_read_unique F B S ((hEq _ _ ht hu).mp hU) hV
    exact he.symm ▸ hv
  · intro t u v ht hu hv hU hV
    obtain ⟨u',v',_,_,hU',hV',hOne,hZero⟩:=N.2 t ht
    have heU:=seq_read_unique F B S ((hEq _ _ ht.1 hu).mp hU) hU'
    have heV:=seq_read_unique F B S ((hEq _ _ (suc_le_of_strict F _ _ ht) hv).mp hV) hV'
    rw [heU,heV]
    exact ⟨hOne,hZero⟩

omit F B S in
theorem vtc0_proves_php : Provable VTC0Theory PHPFormula := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  have hV:Satisfies M V0.Axiom:=fun x hx=>hM x (Or.inl hx)
  let F:=basic_facts M hV s
  have hN:∀ X h,∃ Y,NgCount M h X Y := (numones_sem M n s).mp
    (hM _ (Or.inr rfl) n s)
  apply (php_sentence_sem M n s).mpr
  apply count_rows_imply_php F hV s
  intro h X _
  obtain ⟨Y,hY⟩:=hN X h
  exact ng_count_to_rows F hV s hY

omit F B S in
theorem vtc0_proves_nfin : Provable VTC0Theory NFinFormula := by
  apply (literal_complete _ _).mpr
  intro M hM n s
  have hV:Satisfies M V0.Axiom:=fun x hx=>hM x (Or.inl hx)
  exact (literal_nfin_iff_php M hV n s).mpr (theorem_sound vtc0_proves_php M hM n s)

#print axioms ng_count_step_sem
#print axioms ng_count_sem
#print axioms numones_sem
#print axioms count_seq_bound_sem
#print axioms ng_count_bound
#print axioms ng_count_to_rows
#print axioms vtc0_proves_php
#print axioms vtc0_proves_nfin
end
end PaperI.RelDFA
