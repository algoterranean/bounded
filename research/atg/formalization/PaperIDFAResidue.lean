import PaperIDFASplice

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)

def Residue (M : Model) (m a t r : M.Num) : Prop :=
  (M.le t a∧r=t)∨
  (strict M a t∧M.le t (M.add a a)∧M.add r t=M.add a a)∨
  (strict M (M.add a a) t∧M.add r t=M.add (suc M m) (M.add a a))

include F B S
theorem le_or_gt (a b : M.Num) : M.le a b∨strict M b a := by
  by_cases h:M.le a b
  · exact Or.inl h
  · exact Or.inr ⟨(F.B10 _ _).resolve_left h,fun e=>h (e ▸ le_refl F _)⟩

theorem lt_add_suc (x y : M.Num) : strict M x (M.add (suc M y) x) := by
  refine ⟨by rw [add_comm F B S];exact F.B8 _ _,?_⟩
  intro he
  have hh : M.add (suc M y) x=M.add M.zero x := by rw [zero_add F B S,←he]
  exact F.B1 _ (add_cancel_right F B S _ _ _ hh)

theorem resid_total (m a b t : M.Num) (ha : M.le a m) (hb : M.le b m) (ht : M.le t (M.add a b)) :
    ∃ r,M.le r m∧Residue M m a t r := by
  rcases le_or_gt F B S t a with h|h
  · exact ⟨t,le_trans F B S _ _ _ h ha,Or.inl ⟨h,rfl⟩⟩
  · rcases le_or_gt F B S t (M.add a a) with h2|h2
    · obtain ⟨r,hr⟩:=(le_difference F B S t (M.add a a)).mp h2
      rw [add_comm F B S] at hr
      have hra : M.le r a := by
        apply le_cancel_add_right F B S r a a
        have hh:=add_le_add_left F B S a t r h.1
        rwa [hr] at hh
      exact ⟨r,le_trans F B S _ _ _ hra ha,Or.inr (Or.inl ⟨h,h2,hr⟩)⟩
    · have hi : M.le t (M.add (suc M m) (M.add a a)) := by
        apply le_trans F B S _ _ _ ht
        have h1:=add_le_add_left F B S b m a hb
        have h2':M.le (M.add a m) (M.add (suc M m) (M.add a a)) := by
          rw [add_comm F B S (suc M m) (M.add a a)]
          apply le_trans F B S _ _ _ (add_le_add_right F B S _ _ _ (F.B8 a a))
          exact add_le_add_left F B S _ _ _ (F.B8 m M.one)
        exact le_trans F B S _ _ _ h1 h2'
      obtain ⟨r,hr⟩:=(le_difference F B S t (M.add (suc M m) (M.add a a))).mp hi
      rw [add_comm F B S] at hr
      have hle : M.le r m := by
        have hs:=suc_le_of_strict F _ _ h2
        have hh:=add_le_add_left F B S _ _ r hs
        rw [F.B4,hr,add_comm F B S (suc M m) (M.add a a),F.B4] at hh
        have hh':M.le (M.add r (M.add a a)) (M.add (M.add a a) m) :=
          le_of_suc_le_suc F _ _ hh
        rw [add_comm F B S (M.add a a) m] at hh'
        exact le_cancel_add_right F B S _ _ _ hh'
      exact ⟨r,hle,Or.inr (Or.inr ⟨h2,hr⟩)⟩

theorem residue_unique (m a t r z : M.Num) (hr : Residue M m a t r) (hz : Residue M m a t z) : r=z := by
  have ha : M.le a (M.add a a) := F.B8 _ _
  rcases hr with ⟨h,hr⟩|⟨h,h2,hr⟩|⟨h,hr⟩ <;>
    rcases hz with ⟨k,hz⟩|⟨k,k2,hz⟩|⟨k,hz⟩
  · exact hr.trans hz.symm
  · exact False.elim (k.2 (F.B7 _ _ k.1 h))
  · exact False.elim (k.2 (F.B7 _ _ k.1 (le_trans F B S _ _ _ h ha)))
  · exact False.elim (h.2 (F.B7 _ _ h.1 k))
  · exact add_cancel_right F B S _ _ _ (hr.trans hz.symm)
  · exact False.elim (k.2 (F.B7 _ _ k.1 h2))
  · exact False.elim (h.2 (F.B7 _ _ h.1 (le_trans F B S _ _ _ k ha)))
  · exact False.elim (h.2 (F.B7 _ _ h.1 k2))
  · exact add_cancel_right F B S _ _ _ (hr.trans hz.symm)

theorem residue_zero (m a : M.Num) : Residue M m a M.zero M.zero := Or.inl ⟨F.B9 _,rfl⟩

theorem residue_end (m a b r : M.Num) (ha : M.le a m) (hb : M.le b m)
    (hr : Residue M m a (M.add a b) r) : r=M.zero↔a=b := by
  constructor
  · intro hz;subst r
    rcases hr with ⟨h,e⟩|⟨h,h2,e⟩|⟨h,e⟩
    · have haa : a=M.zero := F.B7 _ _ (e.symm ▸ F.B8 a b) (F.B9 _)
      have hbb : b=M.zero := F.B7 _ _ (e.symm ▸ (by rw [add_comm F B S];exact F.B8 b a)) (F.B9 _)
      exact haa.trans hbb.symm
    · rw [zero_add F B S] at e
      exact (add_cancel_left F B S _ _ _ e).symm
    · rw [zero_add F B S] at e
      have hh := add_le_add_left F B S _ _ a hb
      rw [e,add_comm F B S (suc M m) (M.add a a),add_assoc F B S] at hh
      have he := le_cancel_add_left F B S _ _ _ hh
      have h' := le_trans F B S _ _ _ (by rw [add_comm F B S]; exact F.B8 (suc M m) a) he
      exact False.elim (not_suc_le_self F m h')
  · intro he;subst b
    apply residue_unique F B S m a (M.add a a) r M.zero hr
    by_cases hz : a=M.zero
    · subst a
      rw [F.B3]
      exact residue_zero F B S m M.zero
    · have haa : strict M a (M.add a a) := by
        refine ⟨F.B8 _ _,?_⟩
        intro e
        exact hz (add_cancel_left F B S a a M.zero (by rw [F.B3,←e]))
      exact Or.inr (Or.inl ⟨haa,le_refl F _,zero_add F B S _⟩)

#print axioms le_or_gt
#print axioms lt_add_suc
#print axioms resid_total
#print axioms residue_unique
#print axioms residue_zero
#print axioms residue_end
end
end PaperI.RelDFA
