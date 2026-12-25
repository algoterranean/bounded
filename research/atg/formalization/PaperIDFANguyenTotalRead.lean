import PaperIDFANguyenGraph

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def MinHit (M : Model) (P : M.Str) (i b : M.Num) : Prop :=
  (∃ r,strict M r b∧nBit M P i r∧∀ z,strict M z r→¬nBit M P i z)∨
    (∀ z,strict M z b→¬nBit M P i z)

def minHitFormula : Formula :=
  (NativeFormula.or
    (existsN (free 0) fun r=>NativeFormula.and (lt r (free 0))
      (NativeFormula.and (bit (ngPairF (free 1) r) 0)
        (all r fun z=>imp (lt z r) (NativeFormula.not (bit (ngPairF (free 1) z) 0)))))
    (all (free 0) fun z=>imp (lt z (free 0)) (NativeFormula.not (bit (ngPairF (free 1) z) 0)))) 0

theorem min_hit_sem (M : Model) (b i : M.Num) (P : M.Str) :
    Eval M (push b (fun _=>i)) (fun _=>P) minHitFormula↔MinHit M P i b := by
  simp only [minHitFormula,MinHit,ngPairF,ngPair,ngBase,nBit,free,lt,le,eq,bit,add,mul,succ,one,
    NativeFormula.and,NativeFormula.or,NativeFormula.not,existsN,all,imp,Eval,evalTerm,push,suc,strict]
  grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem min_hit_total (P : M.Str) (i b : M.Num) : MinHit M P i b := by
  apply (min_hit_sem M b i P).mp
  apply induction_at F B minHitFormula (fun _=>i) (fun _=>P)
  · apply (min_hit_sem M M.zero i P).mpr
    exact Or.inr (fun z hz=>False.elim (hz.2 (F.B7 _ _ hz.1 (F.B9 _))))
  · intro t h
    apply (min_hit_sem M (suc M t) i P).mpr
    rcases (min_hit_sem M t i P).mp h with ⟨r,hr,hR,hU⟩|hNo
    · exact Or.inl ⟨r,strict_le_trans F B S _ _ _ hr (F.B8 _ _),hR,hU⟩
    · by_cases hB:nBit M P i t
      · exact Or.inl ⟨t,(F.B11 _ _).mp (le_refl F _),hB,hNo⟩
      · refine Or.inr ?_
        intro z hz
        have hzt: M.le z t := (F.B11 _ _).mpr hz
        by_cases he:z=t
        · subst z;exact hB
        · exact hNo z ⟨hzt,he⟩

theorem seq_read_total (P : M.Str) (i : M.Num) : ∃ r,SeqRead M P i r := by
  rcases min_hit_total F B S P i (M.length P) with ⟨r,hr,hR,hU⟩|hNo
  · exact ⟨r,Or.inl ⟨hr,hR,hU⟩⟩
  · exact ⟨M.length P,Or.inr ⟨hNo,rfl⟩⟩

theorem seq_read_bound {P : M.Str} {i r : M.Num} (h:SeqRead M P i r) : M.le r (M.length P) := by
  rcases h with ⟨hr,_,_⟩|⟨_,he⟩
  · exact hr.1
  · rw [he];exact le_refl F _

#print axioms min_hit_sem
#print axioms min_hit_total
#print axioms seq_read_total
#print axioms seq_read_bound
end
end PaperI.RelDFA
