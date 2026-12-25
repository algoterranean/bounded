import MonotoneTV0
import PaperIIICNBarePow

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section

def pairM (M : Model) (a b : M.Num) : M.Num :=
  M.add (M.mul (M.add a b) (suc M (M.add a b))) (M.add b b)

theorem pairT_model (M : Model) (n : NEnv M) (s : SEnv M) (a b : NTerm) :
    evalTerm M n s (pairT a b)=pairM M (evalTerm M n s a) (evalTerm M n s b) := rfl

variable {M : Model} (F : BasicFacts M) (H : Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem add_mono2 (a b c d : M.Num) (ha : M.le a c) (hb : M.le b d) :
    M.le (M.add a b) (M.add c d) :=
  le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ ha) (add_le_add_left F H s _ _ _ hb)

theorem mul_mono2 (a b c d : M.Num) (ha : M.le a c) (hb : M.le b d) :
    M.le (M.mul a b) (M.mul c d) :=
  le_trans F H s _ _ _ (mul_mono F H s _ _ _ ha) (mul_mono_left F H s _ _ _ hb)

theorem pairM_mono (a b c d : M.Num) (ha : M.le a c) (hb : M.le b d) :
    M.le (pairM M a b) (pairM M c d) := by
  have ht := add_mono2 F H s a b c d ha hb
  exact add_mono2 F H s _ _ _ _ (mul_mono2 F H s _ _ _ _ ht (suc_le_suc F _ _ ht))
    (add_mono2 F H s _ _ _ _ hb hb)

theorem pairM_band (a b : M.Num) :
    strict M (pairM M a b) (M.mul (suc M (M.add a b)) (suc M (suc M (M.add a b)))) := by
  let t := M.add a b
  have hb : M.le b t := by rw [show t=M.add b a from add_comm F H s a b]; exact F.B8 _ _
  have ht : strict M t (suc M t) := (F.B11 _ _).mp (le_refl F _)
  have hh : M.le (M.add b b) (M.add t t) := add_mono2 F H s _ _ _ _ hb hb
  have h₁ := add_strict_left F H s t (suc M t) t ht
  have h₂ : M.le (M.add t (suc M t)) (M.add (suc M t) (suc M t)) :=
    add_le_add_right F H s _ _ _ ht.1
  have h₃ := strict_le_trans F H s _ _ _ h₁ h₂
  have h₄ := le_strict_trans F H s _ _ _ hh h₃
  have eq : M.mul (suc M t) (suc M (suc M t)) =
      M.add (M.mul t (suc M t)) (M.add (suc M t) (suc M t)) := by
    rw [F.B6,suc_mul F H s,add_assoc F H s]
  change strict M (M.add (M.mul t (suc M t)) (M.add b b)) _
  rw [eq]
  exact add_strict_left F H s _ _ _ h₄

theorem pairM_injective (a b c d : M.Num) (h : pairM M a b=pairM M c d) :
    a=c ∧ b=d := by
  let t := M.add a b
  let u := M.add c d
  have hlow1 : M.le (M.mul t (suc M t)) (pairM M a b) := F.B8 _ _
  have hlow2 : M.le (M.mul u (suc M u)) (pairM M c d) := F.B8 _ _
  have hsum : t=u := by
    by_contra hne
    rcases F.B10 t u with htu|hut
    · have hsuc := suc_le_of_strict F t u ⟨htu,hne⟩
      have hprod := mul_mono2 F H s _ _ _ _ hsuc (suc_le_suc F _ _ hsuc)
      exact (strict_le_trans F H s _ _ _ (pairM_band F H s a b) (le_trans F H s _ _ _ hprod hlow2)).2 h
    · have hsuc := suc_le_of_strict F u t ⟨hut,Ne.symm hne⟩
      have hprod := mul_mono2 F H s _ _ _ _ hsuc (suc_le_suc F _ _ hsuc)
      exact (strict_le_trans F H s _ _ _ (pairM_band F H s c d) (le_trans F H s _ _ _ hprod hlow1)).2 h.symm
  have hbd : M.add b b=M.add d d := by
    change M.add (M.mul t (suc M t)) (M.add b b)=M.add (M.mul u (suc M u)) (M.add d d) at h
    rw [hsum] at h
    exact add_cancel_left F H s _ _ _ h
  have hbe : b=d := by
    by_contra hne
    rcases F.B10 b d with hb|hd
    · have hn := add_strict_left F H s b d b ⟨hb,hne⟩
      exact (strict_le_trans F H s _ _ _ hn (add_le_add_right F H s _ _ _ hb)).2 hbd
    · have hn := add_strict_left F H s d b d ⟨hd,Ne.symm hne⟩
      exact (strict_le_trans F H s _ _ _ hn (add_le_add_right F H s _ _ _ hd)).2 hbd.symm
  refine ⟨?_,hbe⟩
  change M.add a b=M.add c d at hsum
  rw [←hbe] at hsum
  exact add_cancel_right F H s _ _ _ hsum

theorem pairM_le_left (a b : M.Num) : M.le a (pairM M a b) := by
  let t := M.add a b
  have h : M.le t (M.mul t (suc M t)) := by
    rw [F.B6,add_comm F H s (M.mul t t) t]
    exact F.B8 _ _
  exact le_trans F H s _ _ _ (F.B8 _ _) (le_trans F H s _ _ _ h (F.B8 _ _))

theorem pairM_le_right (a b : M.Num) : M.le b (pairM M a b) := by
  have h : M.le b (M.add b b) := F.B8 _ _
  have h' : M.le (M.add b b) (pairM M a b) := by
    unfold pairM
    rw [add_comm F H s (M.mul (M.add a b) (suc M (M.add a b))) (M.add b b)]
    exact F.B8 _ _
  exact le_trans F H s _ _ _ h h'

#print axioms pairT_model
#print axioms pairM_mono
#print axioms pairM_band
#print axioms pairM_injective
#print axioms pairM_le_left
#print axioms pairM_le_right
end
end ATG.GuardedResourcePrograms
