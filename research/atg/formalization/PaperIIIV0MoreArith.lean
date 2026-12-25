import PaperIIIV0Arith

namespace ATGPaperIIIV0MoreArith
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith
variable {M : Model} (F : BasicFacts M) (H : Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem zero_mul (a : M.Num) : M.mul M.zero a=M.zero := by
  let p : Formula := .eq (.mul .zero (.var 0)) .zero
  apply induction_at F H p (fun _=>M.zero) s
  · exact F.B5 _
  · intro t ht
    change M.mul M.zero t=M.zero at ht
    change M.mul M.zero (suc M t)=M.zero
    rw [F.B6,ht,F.B3]

theorem suc_mul (a b : M.Num) : M.mul (suc M a) b=M.add (M.mul a b) b := by
  let p : Formula := .eq (.mul (.add (.var 1) .one) (.var 0))
    (.add (.mul (.var 1) (.var 0)) (.var 0))
  apply induction_at F H p (fun _=>a) s
  · change M.mul (suc M a) M.zero=M.add (M.mul a M.zero) M.zero
    rw [F.B5,F.B5,F.B3]
  · intro t ht
    change M.mul (suc M a) t=M.add (M.mul a t) t at ht
    change M.mul (suc M a) (suc M t)=M.add (M.mul a (suc M t)) (suc M t)
    rw [F.B6,F.B6,ht]
    unfold suc
    rw [add_assoc F H s,add_comm F H s t (M.add a M.one),
      add_assoc F H s a M.one t,add_comm F H s M.one t,
      ← add_assoc F H s (M.mul a t) a (M.add t M.one)]

theorem mul_comm (a b : M.Num) : M.mul a b=M.mul b a := by
  let p : Formula := .eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1))
  apply induction_at F H p (fun _=>a) s
  · change M.mul a M.zero=M.mul M.zero a
    rw [F.B5,zero_mul F H s]
  · intro t ht
    change M.mul a t=M.mul t a at ht
    change M.mul a (suc M t)=M.mul (suc M t) a
    rw [F.B6,suc_mul F H s,ht]

theorem add_mul (a b c : M.Num) : M.mul (M.add a b) c=M.add (M.mul a c) (M.mul b c) := by
  let p : Formula := .eq (.mul (.add (.var 1) (.var 2)) (.var 0))
    (.add (.mul (.var 1) (.var 0)) (.mul (.var 2) (.var 0)))
  apply induction_at F H p (pairEnv a b) s
  · change M.mul (M.add a b) M.zero=M.add (M.mul a M.zero) (M.mul b M.zero)
    rw [F.B5,F.B5,F.B5,F.B3]
  · intro t ht
    change M.mul (M.add a b) t=M.add (M.mul a t) (M.mul b t) at ht
    change M.mul (M.add a b) (suc M t)=M.add (M.mul a (suc M t)) (M.mul b (suc M t))
    rw [F.B6,F.B6,F.B6,ht]
    rw [add_assoc F H s,← add_assoc F H s (M.mul b t) a b,add_comm F H s (M.mul b t) a,
        add_assoc F H s a (M.mul b t) b,← add_assoc F H s (M.mul a t) a (M.add (M.mul b t) b)]

theorem mul_add (a b c : M.Num) : M.mul a (M.add b c)=M.add (M.mul a b) (M.mul a c) := by
  rw [mul_comm F H s a (M.add b c),add_mul F H s,mul_comm F H s b a,mul_comm F H s c a]

theorem mul_assoc (a b c : M.Num) : M.mul (M.mul a b) c=M.mul a (M.mul b c) := by
  let p : Formula := .eq (.mul (.mul (.var 1) (.var 2)) (.var 0))
    (.mul (.var 1) (.mul (.var 2) (.var 0)))
  apply induction_at F H p (pairEnv a b) s
  · change M.mul (M.mul a b) M.zero=M.mul a (M.mul b M.zero)
    rw [F.B5,F.B5,F.B5]
  · intro t ht
    change M.mul (M.mul a b) t=M.mul a (M.mul b t) at ht
    change M.mul (M.mul a b) (suc M t)=M.mul a (M.mul b (suc M t))
    rw [F.B6,F.B6,mul_add F H s,ht]

theorem mul_mono (a b c : M.Num) (hab : M.le a b) : M.le (M.mul a c) (M.mul b c) := by
  obtain ⟨d,hd⟩ := (le_difference F H s _ _).mp hab
  rw [← hd,add_mul F H s]
  exact F.B8 _ _

theorem mul_mono_left (a b c : M.Num) (hab : M.le a b) : M.le (M.mul c a) (M.mul c b) := by
  rw [mul_comm F H s c a,mul_comm F H s c b]
  exact mul_mono F H s _ _ _ hab

theorem le_cancel_add_left (a b c : M.Num) (h : M.le (M.add a b) (M.add a c)) : M.le b c := by
  obtain ⟨d,hd⟩ := (le_difference F H s _ _).mp h
  rw [add_assoc F H s] at hd
  have he := add_cancel_left F H s _ _ _ hd
  exact (le_difference F H s _ _).mpr ⟨d,he⟩

theorem le_cancel_add_right (a b c : M.Num) (h : M.le (M.add a c) (M.add b c)) : M.le a b := by
  rw [add_comm F H s a c,add_comm F H s b c] at h
  exact le_cancel_add_left F H s _ _ _ h

theorem strict_cancel_add_left (a b c : M.Num) (h : strict M (M.add a b) (M.add a c)) : strict M b c :=
  ⟨le_cancel_add_left F H s _ _ _ h.1,fun he=>h.2 (congrArg (M.add a) he)⟩

theorem rect_inside_general (i r z k : M.Num) (hi : M.le i r) (hz : strict M z k) :
    strict M (M.add (M.mul i k) z) (M.mul (suc M r) k) := by
  have h := add_strict_left F H s z k (M.mul i k) hz
  rw [← suc_mul F H s] at h
  exact strict_le_trans F H s _ _ _ h (mul_mono F H s _ _ k (suc_le_suc F _ _ hi))

theorem rect_unique_general (i j a b k : M.Num)
    (ha : strict M a k) (hb : strict M b k)
    (he : M.add (M.mul i k) a=M.add (M.mul j k) b) : i=j ∧ a=b := by
  have hi : i=j := by
    by_cases hij : i=j
    · exact hij
    · rcases F.B10 i j with h|h
      · have hl := suc_le_of_strict F _ _ ⟨h,hij⟩
        have h1 := rect_inside_general F H s i i a k (le_refl F _) ha
        have h2 := mul_mono F H s _ _ k hl
        have h3 := F.B8 (M.mul j k) b
        have hn := strict_le_trans F H s _ _ _ h1 (le_trans F H s _ _ _ h2 h3)
        exact False.elim (hn.2 he)
      · have hl := suc_le_of_strict F _ _ ⟨h,Ne.symm hij⟩
        have h1 := rect_inside_general F H s j j b k (le_refl F _) hb
        have h2 := mul_mono F H s _ _ k hl
        have h3 := F.B8 (M.mul i k) a
        have hn := strict_le_trans F H s _ _ _ h1 (le_trans F H s _ _ _ h2 h3)
        exact False.elim (hn.2 he.symm)
  subst j
  exact ⟨rfl,add_cancel_left F H s _ _ _ he⟩

end ATGPaperIIIV0MoreArith
#print axioms ATGPaperIIIV0MoreArith.zero_mul
#print axioms ATGPaperIIIV0MoreArith.suc_mul
#print axioms ATGPaperIIIV0MoreArith.mul_comm
#print axioms ATGPaperIIIV0MoreArith.add_mul
#print axioms ATGPaperIIIV0MoreArith.mul_add
#print axioms ATGPaperIIIV0MoreArith.mul_assoc
#print axioms ATGPaperIIIV0MoreArith.mul_mono
#print axioms ATGPaperIIIV0MoreArith.mul_mono_left
#print axioms ATGPaperIIIV0MoreArith.le_cancel_add_left
#print axioms ATGPaperIIIV0MoreArith.le_cancel_add_right
#print axioms ATGPaperIIIV0MoreArith.strict_cancel_add_left
#print axioms ATGPaperIIIV0MoreArith.rect_inside_general
#print axioms ATGPaperIIIV0MoreArith.rect_unique_general
