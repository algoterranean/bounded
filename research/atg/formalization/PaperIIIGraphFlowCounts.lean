import PaperIDFACountSegment
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 2500000

def zeroCountFormula : Formula :=
  (all (free 1) fun u=>imp (atRow (succ (free 1)) (free 0) u 1)
    (PaperI.NativeFormula.iff (eq u zero) (all (free 0) fun j=>imp (lt j (free 0))
      (PaperI.NativeFormula.not (bit j 0))))) 0

theorem zero_count_sem (M : Model) (t h : M.Num) (X C : M.Str) :
    Eval M (pairEnv t h) (pairEnv X C) zeroCountFormula↔
    ∀ u,M.le u h→ row M (suc M h) t u C→
      (u=M.zero↔∀ j,strict M j t→¬M.bit j X) := by
  simp only [zeroCountFormula,all,imp,atRow,addr,bit,free,succ,one,eq,zero,lt,add,mul,PaperI.NativeFormula.and,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.not,Eval,evalTerm,push,pairEnv,if_true,if_false,Nat.one_ne_zero,row,suc,strict]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem supplied_count_zero_iff {h t u : M.Num} {X C : M.Str} (HC:CountRows M h X C)
    (ht:M.le t h) (hU:CountAt M h t u C) :
    u=M.zero↔∀ j,strict M j t→¬M.bit j X := by
  have H:=bounded_induction F B zeroCountFormula (fun _=>h) (pairEnv X C) t
    (by
      apply (zero_count_sem _ _ _ _ _).mpr
      intro v hv hV
      have he:=count_unique F B S HC (F.B9 _) ⟨(F.B11 _ _).mp hv,hV⟩
        ⟨(F.B11 _ _).mp (F.B9 _),HC.2.1⟩
      refine ⟨fun _ j hj=>False.elim (hj.2 (F.B7 _ _ hj.1 (F.B9 _))),fun _=>he⟩)
    (by
      intro i hi hIH
      apply (zero_count_sem _ _ _ _ _).mpr
      intro v hv hV
      have hiH:=strict_le_trans F B S _ _ _ hi ht
      obtain ⟨w,hw⟩:=count_exists F B S HC hiH.1
      have hStep:=count_step F B S HC hiH hw ⟨(F.B11 _ _).mp hv,hV⟩
      have hW: w=M.zero↔∀ j,strict M j i→¬M.bit j X :=
        (zero_count_sem M i h X C).mp hIH w ((F.B11 _ _).mpr hw.1) hw.2
      by_cases hB:M.bit i X
      · have hNe:v≠M.zero:=by rw [hStep.1 hB];exact F.B1 _
        exact ⟨fun h=>False.elim (hNe h),fun h=>False.elim (h i ((F.B11 _ _).mp (le_refl F _)) hB)⟩
      · rw [hStep.2 hB,hW]
        refine ⟨?_,?_⟩
        · intro H' j hj
          have hji: M.le j i := (F.B11 _ _).mpr hj
          by_cases he:j=i
          · exact he ▸ hB
          · exact H' _ ⟨hji,he⟩
        · intro H' j hj
          exact H' _ (strict_le_trans F B S _ _ _ hj (F.B8 _ _)))
  exact (zero_count_sem M t h X C).mp H u ((F.B11 _ _).mpr hU.1) hU.2

theorem supplied_count_positive_iff {h t u : M.Num} {X C : M.Str} (HC:CountRows M h X C)
    (ht:M.le t h) (hU:CountAt M h t u C) :
    strict M M.zero u↔∃ j,strict M j t∧M.bit j X := by
  rw [strict,show (M.le M.zero u∧M.zero≠u)↔u≠M.zero from ⟨fun h=>Ne.symm h.2,fun h=>⟨F.B9 _,Ne.symm h⟩⟩]
  rw [←not_iff_not]
  have H:=supplied_count_zero_iff F B S HC ht hU
  push_neg
  exact H

#print axioms zero_count_sem
#print axioms supplied_count_zero_iff
#print axioms supplied_count_positive_iff
end
end PaperIII.GraphCert
