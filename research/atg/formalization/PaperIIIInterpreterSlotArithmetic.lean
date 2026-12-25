import PaperIIIInterpreterLogical

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def beforeSwap (M : Model) (g : M.Num) := M.add (M.mul g (gateSize M g)) g
def beforePut (M : Model) (g : M.Num) := M.add M.one (M.add g g)

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem layerSize_swap (g : M.Num) : layerSize M g=suc M (beforeSwap M g) := by
  rw [normal_layerSize M HV s]
  unfold beforeSwap
  rw [F.B4]

theorem swap_index (g z : M.Num) : slotAddr M g (.swap z)=M.add (layerStart M g z) (beforeSwap M g) := by
  simp only [slotAddr,F.B3,beforeSwap,layer_slot_addr F HV s]

theorem swap_next (g z : M.Num) : suc M (slotAddr M g (.swap z))=layerStart M g (suc M z) := by
  rw [layerStart_suc F HV s,layerSize_swap F HV s,swap_index F HV s,F.B4]

theorem put_index (g z x : M.Num) : slotAddr M g (.putGate z x)=M.add (readIndex M g z x g) g := by
  simp only [slotAddr,readIndex,layerAddr,gateAddr,F.B3,add_assoc F HV s]

theorem read_index_offset (g z x u : M.Num) : readIndex M g z x u=M.add (readIndex M g z x M.zero) u := by
  simp only [readIndex,layerAddr,gateAddr,F.B3,add_assoc F HV s]

theorem rewind_index_offset (g z x u : M.Num) :
    slotAddr M g (.rewindGate z x u)=M.add (readIndex M g z x g) u := by
  simp only [slotAddr,readIndex,layerAddr,gateAddr,add_assoc F HV s]

theorem layer_interval (g d z u : M.Num) (hz : strict M z d) (hu : strict M u (beforeSwap M g)) :
    ∃ S, SlotWell M g d S ∧ outerTag M S=2 ∧ row M S=z ∧ layerTag M S≠2 ∧
      slotAddr M g S=M.add (layerStart M g z) u := by
  have hul : strict M u (layerSize M g) := by
    rw [layerSize_swap F HV s]
    exact (F.B11 _ _).mp hu.1
  obtain ⟨S,hS,hO,hR,hL⟩:=layer_cover F HV s g d z u hz hul
  have htag : layerTag M S≠2 := by
    intro ht
    cases S <;> simp_all [layerTag,outerTag,layerOff,beforeSwap,F.B3]
    exact hu.2 rfl
  have hAddr : slotAddr M g S=layerAddr M g (row M S) (layerOff M g S) := by
    cases S <;> simp_all [outerTag,slotAddr,row,layerOff,layerVal,gate,gateOff]
  refine ⟨S,hS,hO,hR,htag,?_⟩
  rw [hAddr,hR,hL,layer_slot_addr F HV s]

theorem actual_offset (start len k : M.Num) (hstart : M.le start k)
    (hfinish : strict M k (M.add start len)) :
    ∃ u,strict M u len ∧ k=M.add start u := by
  obtain ⟨u,he⟩:=(le_difference F HV s start k).mp hstart
  exact ⟨u,strict_cancel_add_left F HV s _ _ _ (he ▸ hfinish),he.symm⟩

theorem segment_value_between (dst : Bool) (n T start finish h : M.Num) (W : M.Str)
    (hle : M.le start finish)
    (H : ∀ k,M.le start k→strict M k finish→
      (CmdValue M dst n T W (suc M k) h ↔ CmdValue M dst n T W k h)) :
    CmdValue M dst n T W finish h ↔ CmdValue M dst n T W start h := by
  obtain ⟨len,he⟩:=(le_difference F HV s start finish).mp hle
  rw [←he]
  apply command_value_segment F HV s dst n T start h len W
  intro u hu
  exact H _ (F.B8 _ _) (he ▸ add_strict_left F HV s _ _ _ hu)

theorem init_region (g k : M.Num) (hk : strict M k (M.add g g)) :
    (strict M k g) ∨ ∃ u,strict M u g ∧ k=M.add g u := by
  by_cases h:strict M k g
  · exact Or.inl h
  · have hg:M.le g k:=by
      rcases F.B10 g k with h'|h'
      · exact h'
      · by_cases he:k=g
        · rw [he]; exact le_refl F _
        · exact False.elim (h ⟨h',he⟩)
    exact Or.inr (actual_offset F HV s g g k hg hk)

#print axioms layerSize_swap
#print axioms swap_index
#print axioms swap_next
#print axioms put_index
#print axioms read_index_offset
#print axioms rewind_index_offset
#print axioms layer_interval
#print axioms actual_offset
#print axioms segment_value_between
#print axioms init_region
end ATGPaperIIIInterpreterSchedule
