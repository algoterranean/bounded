import PaperIIIInterpreterSlotArithmetic
import PaperIIIInterpreterHeads

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIINativePlan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- Exact head positions at the beginning of each scheduled command.
    During rewind use the bounded equation p+u=g rather than subtraction. -/
def SlotHeads (M : Model) (g : M.Num) (S : Slot M) (p q : M.Num) : Prop :=
  match S with
  | .load x => p=x ∧ q=M.zero
  | .rewindInit u => M.add p u=g ∧ q=M.zero
  | .beginGate _ x => p=M.zero ∧ q=x
  | .readGate _ x u => p=u ∧ q=x
  | .rewindGate _ x u => M.add p u=g ∧ q=x
  | .putGate _ x => p=M.zero ∧ q=x
  | .rewindDest _ u => p=M.zero ∧ M.add q u=g
  | .swap _ => p=M.zero ∧ q=M.zero

def HeadPlan (M : Model) (g d j p q : M.Num) : Prop :=
  (∃ S,SlotWell M g d S ∧ slotAddr M g S=j ∧ SlotHeads M g S p q) ∨
  (j=streamSize M g d ∧ p=M.zero ∧ q=M.zero)

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem strict_suc_cases (u g : M.Num) (h : strict M u g) :
    strict M (suc M u) g ∨ suc M u=g := by
  have hle:=suc_le_of_strict F _ _ h
  by_cases he:suc M u=g
  · exact Or.inr he
  · exact Or.inl ⟨hle,he⟩

theorem positive_of_ne_zero (g : M.Num) (h:g≠M.zero) : strict M M.zero g :=
  ⟨F.B9 _,Ne.symm h⟩

theorem layerBegin_index (g z : M.Num) :
    slotAddr M g (.beginGate z M.zero)=layerStart M g z := by
  simp only [slotAddr,gateAddr,layer_slot_addr F HV s,zero_mul F HV s,F.B3]

theorem firstRewind_index (g : M.Num) :
    slotAddr M g (.rewindInit M.zero)=g := F.B3 g

theorem init_end (g : M.Num) : streamSize M g M.zero=M.add g g := by
  rw [normal_streamSize M HV s,zero_mul F HV s,F.B3]

theorem layerStart_end (g d : M.Num) : layerStart M g d=streamSize M g d := by
  rw [normal_streamSize M HV s]
  rfl

theorem zeroLayerSwap (z : M.Num) : slotAddr M M.zero (.swap z)=layerStart M M.zero z := by
  rw [swap_index F HV s]
  simp only [beforeSwap,zero_mul F HV s,F.B3]

theorem gateSize_put (g : M.Num) : gateSize M g=suc M (beforePut M g) := by
  rw [normal_gateSize M HV s]
  unfold beforePut
  have he : nv M 2=M.add M.one M.one := by
    rw [←nv_one F HV s,nv_add F]
  rw [he,add_comm F HV s M.one (M.add g g)]
  rw [←add_assoc F HV s];rfl

theorem put_suc_index (g z x : M.Num) :
    suc M (slotAddr M g (.putGate z x))=layerAddr M g z (M.mul (suc M x) (gateSize M g)) := by
  simp only [slotAddr,gateAddr,F.B3,layerAddr,beforePut]
  have he:gateSize M g=suc M (M.add M.one (M.add g g)):=gateSize_put F HV s g
  rw [suc_mul F HV s,he]
  simp only [F.B4]

theorem rewindGate_suc_index (g z x u : M.Num) :
    suc M (slotAddr M g (.rewindGate z x u))=slotAddr M g (.rewindGate z x (suc M u)) := by
  simp only [slotAddr,gateAddr,layerAddr,F.B4]

theorem rewindGate_end_index (g z x u : M.Num) (he:suc M u=g) :
    suc M (slotAddr M g (.rewindGate z x u))=slotAddr M g (.putGate z x) := by
  rw [rewindGate_suc_index F HV s,he]
  simp only [slotAddr,F.B3]

theorem rewindDest_suc_index (g z u : M.Num) :
    suc M (slotAddr M g (.rewindDest z u))=slotAddr M g (.rewindDest z (suc M u)) := by
  simp only [slotAddr,layerAddr,F.B4]

theorem rewindDest_end_index (g z u : M.Num) (he:suc M u=g) :
    suc M (slotAddr M g (.rewindDest z u))=slotAddr M g (.swap z) := by
  rw [rewindDest_suc_index F HV s,he]
  simp only [slotAddr,F.B3]

theorem put_next_gate (g z x : M.Num) :
    suc M (slotAddr M g (.putGate z x))=slotAddr M g (.beginGate z (suc M x)) := by
  rw [put_suc_index F HV s]
  simp only [slotAddr,gateAddr,F.B3]

theorem put_next_rewind (g z x : M.Num) (he:suc M x=g) :
    suc M (slotAddr M g (.putGate z x))=slotAddr M g (.rewindDest z M.zero) := by
  rw [put_suc_index F HV s,he]
  simp only [slotAddr,F.B3]

theorem initial_headPlan (g d : M.Num) : HeadPlan M g d M.zero M.zero M.zero := by
  by_cases hg:g=M.zero
  · subst g
    by_cases hd:d=M.zero
    · subst d
      right
      exact ⟨by rw [init_end F HV s,F.B3],rfl,rfl⟩
    · left
      refine ⟨.swap M.zero,positive_of_ne_zero F HV s d hd,?_,rfl,rfl⟩
      rw [zeroLayerSwap F HV s,layerStart_zero F HV s,F.B3]
  · left
    exact ⟨.load M.zero,positive_of_ne_zero F HV s g hg,rfl,rfl,rfl⟩

theorem slotHeads_bound (g d : M.Num) (S : Slot M) (hS : SlotWell M g d S) (p q : M.Num)
    (H : SlotHeads M g S p q) : M.le p g ∧ M.le q g := by
  cases S with
  | load x=>obtain ⟨rfl,rfl⟩:=H;exact ⟨hS.1,F.B9 _⟩
  | rewindInit u=>obtain ⟨hp,rfl⟩:=H;exact ⟨hp ▸ F.B8 p u,F.B9 _⟩
  | beginGate z x=>obtain ⟨rfl,rfl⟩:=H;exact ⟨F.B9 _,hS.2.1⟩
  | readGate z x u=>obtain ⟨rfl,rfl⟩:=H;exact ⟨hS.2.2.1,hS.2.1.1⟩
  | rewindGate z x u=>obtain ⟨hp,rfl⟩:=H;exact ⟨hp ▸ F.B8 p u,hS.2.1.1⟩
  | putGate z x=>obtain ⟨rfl,rfl⟩:=H;exact ⟨F.B9 _,hS.2.1⟩
  | rewindDest z u=>obtain ⟨rfl,hq⟩:=H;exact ⟨F.B9 _,hq ▸ F.B8 q u⟩
  | swap z=>obtain ⟨rfl,rfl⟩:=H;exact ⟨F.B9 _,F.B9 _⟩

theorem slotHeads_unique (g : M.Num) (S : Slot M) (p q p' q' : M.Num)
    (H : SlotHeads M g S p q) (H' : SlotHeads M g S p' q') : p=p' ∧ q=q' := by
  cases S <;> simp only [SlotHeads] at H H'
  all_goals first | exact ⟨H.1.trans H'.1.symm,H.2.trans H'.2.symm⟩ |
    exact ⟨add_cancel_right F HV s _ _ _ (H.1.trans H'.1.symm),H.2.trans H'.2.symm⟩ |
    exact ⟨H.1.trans H'.1.symm,add_cancel_right F HV s _ _ _ (H.2.trans H'.2.symm)⟩

#print axioms strict_suc_cases
#print axioms layerBegin_index
#print axioms gateSize_put
#print axioms put_suc_index
#print axioms rewindGate_suc_index
#print axioms rewindDest_suc_index
#print axioms initial_headPlan
#print axioms slotHeads_bound
#print axioms slotHeads_unique
end ATGPaperIIIInterpreterSchedule
