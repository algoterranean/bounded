import PaperIDFAResidue
import PaperIDFACycle

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem residue_up (m a t r z : M.Num) (ha : M.le a m) (ht : strict M t a)
    (hr : Residue M m a t r) (hz : Residue M m a (suc M t) z) :
    CycleUp M m r z := by
  have hR:=residue_unique F B S m a t r t hr (Or.inl ⟨ht.1,rfl⟩)
  have hZ:=residue_unique F B S m a (suc M t) z (suc M t) hz
    (Or.inl ⟨suc_le_of_strict F _ _ ht,rfl⟩)
  rw [hR,hZ]
  exact Or.inr ⟨strict_le_trans F B S _ _ _ ht ha,rfl⟩

theorem residue_balance (m a t r : M.Num) (ht : M.le a t) (ha : M.le t (M.add a a))
    (hr : Residue M m a t r) : M.add r t=M.add a a := by
  rcases hr with ⟨h,hr⟩|⟨h,h2,hr⟩|⟨h,hr⟩
  · rw [hr,F.B7 _ _ h ht]
  · exact hr
  · exact False.elim (h.2 (F.B7 _ _ h.1 ha))

theorem residue_wrapped (m a t r : M.Num) (ht : strict M (M.add a a) t)
    (hr : Residue M m a t r) : M.add r t=M.add (suc M m) (M.add a a) := by
  rcases hr with ⟨h,hr⟩|⟨h,h2,hr⟩|⟨h,hr⟩
  · exact False.elim (ht.2 (F.B7 _ _ ht.1 (le_trans F B S _ _ _ h (F.B8 _ _))))
  · exact False.elim (ht.2 (F.B7 _ _ ht.1 h2))
  · exact hr

theorem residue_down (m a t r z : M.Num) (ha : M.le a t) (hm : M.le r m)
    (hr : Residue M m a t r) (hz : Residue M m a (suc M t) z) :
    CycleUp M m z r := by
  by_cases hlt : strict M t (M.add a a)
  · have h1:=residue_balance F B S m a t r ha hlt.1 hr
    have h2:=residue_balance F B S m a (suc M t) z (le_suc F _ _ ha)
      (suc_le_of_strict F _ _ hlt) hz
    have h3 : r=suc M z := by
      apply add_cancel_right F B S _ _ t
      rw [suc_add F B S,←F.B4,h1,h2]
    exact Or.inr ⟨(F.B11 z z).mp (le_refl F _) |> fun hh=>strict_le_trans F B S _ _ _ hh (h3 ▸ hm),h3⟩
  · by_cases he:t=M.add a a
    · have h1:=residue_balance F B S m a t r ha (he ▸ le_refl F _) hr
      have hr0 : r=M.zero := by
        apply add_cancel_right F B S r M.zero t
        rw [zero_add F B S,h1,he]
      have h2:=residue_wrapped F B S m a (suc M t) z
        (he ▸ (F.B11 t t).mp (le_refl F t)) hz
      have hzM : z=m := by
        apply add_cancel_right F B S z m (suc M t)
        rw [h2,F.B4,←suc_add F B S,he]
      exact Or.inl ⟨hzM,hr0⟩
    · have hgt : strict M (M.add a a) t := ⟨(F.B10 _ _).resolve_right (fun h=>hlt ⟨h,he⟩),Ne.symm he⟩
      have h1:=residue_wrapped F B S m a t r hgt hr
      have hnext : strict M (M.add a a) (suc M t) :=
        strict_le_trans F B S _ _ _ hgt (F.B8 _ _)
      have h2:=residue_wrapped F B S m a (suc M t) z hnext hz
      have h3 : r=suc M z := by
        apply add_cancel_right F B S _ _ t
        rw [suc_add F B S,←F.B4,h1,h2]
      exact Or.inr ⟨strict_le_trans F B S _ _ _ ((F.B11 z z).mp (le_refl F _)) (h3 ▸ hm),h3⟩

#print axioms residue_up
#print axioms residue_balance
#print axioms residue_wrapped
#print axioms residue_down
end
end PaperI.RelDFA
