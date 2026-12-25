import PaperIIIInterpreterHeadGeometry

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePlan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

def SlotMotion (M : Model) (S : Slot M) (p q p' q' : M.Num) : Prop :=
  match S with
  | .load _ | .readGate _ _ _ => Move M p p' (nv M 2) ∧ Move M q q' (nv M 1)
  | .rewindInit _ | .rewindGate _ _ _ => Move M p p' (nv M 0) ∧ Move M q q' (nv M 1)
  | .beginGate _ _ => Move M p p' (nv M 1) ∧ Move M q q' (nv M 1)
  | .putGate _ _ => Move M p p' (nv M 1) ∧ Move M q q' (nv M 2)
  | .rewindDest _ _ => Move M p p' (nv M 1) ∧ Move M q q' (nv M 0)
  | .swap _ => p'=q ∧ q'=p

theorem headStep_slot (M : Model) (I G E : M.Str) (S : Slot M) (p q p' q' : M.Num) :
    HeadStep M (opcode M I G E S) p q p' q' ↔ SlotMotion M S p q p' q' := by
  classical
  cases S <;> simp [HeadStep,opcode,SlotMotion,srcMove,dstMove]
  all_goals split <;> simp_all

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem move_right_exact (p p' : M.Num) (H : Move M p p' (nv M 2)) : p'=suc M p := by
  rcases H with ⟨h,_⟩|⟨h,_⟩|⟨_,he⟩
  · exact False.elim (nv_ne F 2 0 (by decide) h)
  · rw [←nv_one F HV s] at h
    exact False.elim (nv_ne F 2 1 (by decide) h)
  · exact he

theorem move_still_exact (p p' : M.Num) (H : Move M p p' (nv M 1)) : p'=p := by
  rcases H with ⟨h,_⟩|⟨_,he⟩|⟨h,_⟩
  · exact False.elim (nv_ne F 1 0 (by decide) h)
  · exact he.symm
  · exact False.elim (nv_ne F 1 2 (by decide) h)

theorem move_left_exact (p p' : M.Num) (hp:p≠M.zero) (H : Move M p p' (nv M 0)) : p=suc M p' := by
  rcases H with ⟨_,h⟩|⟨h,_⟩|⟨h,_⟩
  · exact h.elim (fun he=>False.elim (hp he.1)) id
  · rw [←nv_one F HV s] at h
    exact False.elim (nv_ne F 0 1 (by decide) h)
  · exact False.elim (nv_ne F 0 2 (by decide) h)

theorem rewind_decrement (p p' u g : M.Num) (hu:strict M u g) (hp:M.add p u=g)
    (hm:Move M p p' (nv M 0)) : M.add p' (suc M u)=g := by
  have hp0:p≠M.zero := by
    intro h
    rw [h,zero_add F HV s] at hp
    exact hu.2 hp
  have hm' := move_left_exact F HV s p p' hp0 hm
  rw [F.B4,←suc_add F HV s,←hm',hp]

theorem rewind_finished (p g : M.Num) (he:M.add p g=g) : p=M.zero :=
  add_cancel_right F HV s p M.zero g (he.trans (zero_add F HV s g).symm)

theorem slot_head_plan_step (g d : M.Num) (S : Slot M) (hS : SlotWell M g d S)
    (p q p' q' : M.Num) (H : SlotHeads M g S p q) (Hstep : SlotMotion M S p q p' q') :
    HeadPlan M g d (suc M (slotAddr M g S)) p' q' := by
  cases S with
  | load x =>
    obtain ⟨hp,hq⟩:=H
    subst p
    subst q
    have hp' := move_right_exact F HV s _ _ Hstep.1
    have hq' := move_still_exact F HV s _ _ Hstep.2
    subst p'; subst q'
    rcases strict_suc_cases F HV s x g hS with hx|hx
    · exact Or.inl ⟨.load (suc M x),hx,rfl,rfl,rfl⟩
    · have hg0 : strict M M.zero g := le_strict_trans F HV s _ _ _ (F.B9 _) hS
      refine Or.inl ⟨.rewindInit M.zero,hg0,?_,?_,rfl⟩
      · rw [firstRewind_index F HV s,←hx];rfl
      · rw [F.B3,hx]
  | rewindInit u =>
    obtain ⟨hP,hQ⟩:=H
    subst q
    have hp' := rewind_decrement F HV s p p' u g hS hP Hstep.1
    have hq' := move_still_exact F HV s _ _ Hstep.2
    subst q'
    rcases strict_suc_cases F HV s u g hS with hu|hu
    · refine Or.inl ⟨.rewindInit (suc M u),hu,?_,hp',rfl⟩
      simp only [slotAddr,F.B4]
    · rw [hu] at hp'
      have h0:=rewind_finished F HV s p' g hp'
      subst p'
      have hNext : suc M (slotAddr M g (.rewindInit u))=M.add g g := by
        simp only [slotAddr,←F.B4,hu]
      by_cases hd:d=M.zero
      · subst d
        exact Or.inr ⟨hNext.trans (init_end F HV s g).symm,rfl,rfl⟩
      · have hg:strict M M.zero g := le_strict_trans F HV s _ _ _ (F.B9 _) hS
        refine Or.inl ⟨.beginGate M.zero M.zero,⟨positive_of_ne_zero F HV s d hd,hg⟩,?_,rfl,rfl⟩
        rw [layerBegin_index F HV s,layerStart_zero F HV s,hNext]
  | beginGate z x =>
    obtain ⟨hp,hq⟩:=H
    subst p
    subst q
    have hp' := move_still_exact F HV s _ _ Hstep.1
    have hq' := move_still_exact F HV s _ _ Hstep.2
    subst p'; subst q'
    have hg:strict M M.zero g := le_strict_trans F HV s _ _ _ (F.B9 _) hS.2
    exact Or.inl ⟨.readGate z x M.zero,⟨hS.1,hS.2,hg⟩,readIndex_begin F HV s _ _ _,rfl,rfl⟩
  | readGate z x u =>
    obtain ⟨hp,hq⟩:=H
    subst p
    subst q
    have hp':=move_right_exact F HV s _ _ Hstep.1
    have hq':=move_still_exact F HV s _ _ Hstep.2
    subst p'; subst q'
    rcases strict_suc_cases F HV s u g hS.2.2 with hu|hu
    · exact Or.inl ⟨.readGate z x (suc M u),⟨hS.1,hS.2.1,hu⟩,(readIndex_suc F HV s _ _ _ _),rfl,rfl⟩
    · have hg:strict M M.zero g:=le_strict_trans F HV s _ _ _ (F.B9 _) hS.2.2
      refine Or.inl ⟨.rewindGate z x M.zero,⟨hS.1,hS.2.1,hg⟩,?_,?_,rfl⟩
      · have Hs:=readIndex_suc F HV s g z x u
        rw [hu,readIndex_end F HV s] at Hs
        exact Hs
      · rw [F.B3,hu]
  | rewindGate z x u =>
    obtain ⟨hp,hq⟩:=H
    subst q
    have hp' := rewind_decrement F HV s p p' u g hS.2.2 hp Hstep.1
    have hq' := move_still_exact F HV s _ _ Hstep.2
    subst q'
    rcases strict_suc_cases F HV s u g hS.2.2 with hu|hu
    · exact Or.inl ⟨.rewindGate z x (suc M u),⟨hS.1,hS.2.1,hu⟩,
        (rewindGate_suc_index F HV s _ _ _ _).symm,hp',rfl⟩
    · rw [hu] at hp'
      have h0:=rewind_finished F HV s p' g hp'
      subst p'
      exact Or.inl ⟨.putGate z x,⟨hS.1,hS.2.1⟩,(rewindGate_end_index F HV s _ _ _ _ hu).symm,rfl,rfl⟩
  | putGate z x =>
    obtain ⟨hp,hq⟩:=H
    subst p
    subst q
    have hp':=move_still_exact F HV s _ _ Hstep.1
    have hq':=move_right_exact F HV s _ _ Hstep.2
    subst p';subst q'
    rcases strict_suc_cases F HV s x g hS.2 with hx|hx
    · exact Or.inl ⟨.beginGate z (suc M x),⟨hS.1,hx⟩,(put_next_gate F HV s _ _ _).symm,rfl,rfl⟩
    · have hg:strict M M.zero g:=le_strict_trans F HV s _ _ _ (F.B9 _) hS.2
      refine Or.inl ⟨.rewindDest z M.zero,⟨hS.1,hg⟩,(put_next_rewind F HV s _ _ _ hx).symm,rfl,?_⟩
      rw [F.B3,hx]
  | rewindDest z u =>
    obtain ⟨hp,hq⟩:=H
    subst p
    have hp':=move_still_exact F HV s _ _ Hstep.1
    have hq':=rewind_decrement F HV s q q' u g hS.2 hq Hstep.2
    subst p'
    rcases strict_suc_cases F HV s u g hS.2 with hu|hu
    · exact Or.inl ⟨.rewindDest z (suc M u),⟨hS.1,hu⟩,(rewindDest_suc_index F HV s _ _ _).symm,rfl,hq'⟩
    · rw [hu] at hq'
      have h0:=rewind_finished F HV s q' g hq'
      subst q'
      exact Or.inl ⟨.swap z,hS.1,(rewindDest_end_index F HV s _ _ _ hu).symm,rfl,rfl⟩
  | swap z =>
    obtain ⟨hp,hq⟩:=H
    subst p
    subst q
    obtain ⟨hp',hq'⟩:=Hstep
    subst p'
    subst q'
    rcases strict_suc_cases F HV s z d hS with hz|hz
    · by_cases hg:g=M.zero
      · subst g
        refine Or.inl ⟨.swap (suc M z),hz,?_,rfl,rfl⟩
        rw [zeroLayerSwap F HV s,swap_next F HV s]
      · refine Or.inl ⟨.beginGate (suc M z) M.zero,⟨hz,positive_of_ne_zero F HV s g hg⟩,?_,rfl,rfl⟩
        rw [layerBegin_index F HV s,swap_next F HV s]
    · right
      exact ⟨by rw [swap_next F HV s,hz,layerStart_end F HV s],rfl,rfl⟩

#print axioms headStep_slot
#print axioms move_right_exact
#print axioms move_still_exact
#print axioms move_left_exact
#print axioms rewind_decrement
#print axioms slot_head_plan_step
end ATGPaperIIIInterpreterSchedule
