import PaperIIIInterpreterSchedule

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def row (M : Model) : Slot M→M.Num
  | .load _ | .rewindInit _ => M.zero
  | .beginGate z _ | .readGate z _ _ | .rewindGate z _ _ | .putGate z _ | .rewindDest z _ | .swap z => z
def gate (M : Model) : Slot M→M.Num
  | .beginGate _ x | .readGate _ x _ | .rewindGate _ x _ | .putGate _ x => x
  | _ => M.zero
def outerTag (M : Model) : Slot M→Nat
  | .load _ => 0
  | .rewindInit _ => 1
  | _ => 2
def layerTag (M : Model) : Slot M→Nat
  | .rewindDest _ _ => 1
  | .swap _ => 2
  | _ => 0
def gateTag (M : Model) : Slot M→Nat
  | .readGate _ _ _ => 1
  | .rewindGate _ _ _ => 2
  | .putGate _ _ => 3
  | _ => 0
def leaf (M : Model) : Slot M→M.Num
  | .load x | .rewindInit x => x
  | .readGate _ _ u | .rewindGate _ _ u | .rewindDest _ u => u
  | _ => M.zero
def gateOff (M : Model) (g : M.Num) : Slot M→M.Num
  | .readGate _ _ u => M.add M.one u
  | .rewindGate _ _ u => M.add M.one (M.add g u)
  | .putGate _ _ => M.add M.one (M.add g (M.add g M.zero))
  | _ => M.zero
def layerVal (M : Model) (g : M.Num) (S : Slot M) : M.Num :=
  match S with
  | .rewindDest _ u => u
  | .swap _ => M.zero
  | _ => gateAddr M g (gate M S) (gateOff M g S)
def layerOff (M : Model) (g : M.Num) (S : Slot M) : M.Num :=
  match S with
  | .rewindDest _ u => M.add (M.mul g (gateSize M g)) u
  | .swap _ => M.add (M.mul g (gateSize M g)) (M.add g M.zero)
  | _ => layerVal M g S
def outerVal (M : Model) (g : M.Num) (S : Slot M) : M.Num :=
  match S with
  | .load x | .rewindInit x => x
  | _ => M.add (M.mul (row M S) (layerSize M g)) (layerOff M g S)

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem gate_loc_all (g d : M.Num) (S : Slot M) (h : SlotWell M g d S)
    (ho : outerTag M S=2) (hl : layerTag M S=0) :
    Located M (gateBands M g) (gateOff M g S) (gateTag M S) (leaf M S) := by
  cases S with
  | load x | rewindInit x => simp [outerTag] at ho
  | rewindDest z u | swap z => simp [layerTag] at hl
  | beginGate z x=>exact gateBegin_loc F HV s _
  | readGate z x u=>exact gateRead_loc F HV s _ _ h.2.2
  | rewindGate z x u=>exact gateRewind_loc F HV s _ _ h.2.2
  | putGate z x=>exact gatePut_loc F HV s _

theorem layer_loc_all (g d : M.Num) (S : Slot M) (h : SlotWell M g d S)
    (ho : outerTag M S=2) :
    Located M (layerBands M g) (layerOff M g S) (layerTag M S) (layerVal M g S) := by
  cases S with
  | load x | rewindInit x => simp [outerTag] at ho
  | beginGate z x =>
    exact layer_gate_loc F HV s _ _ _ h.2
      (gate_pos F HV s _ _ _ _ (gateBegin_loc F HV s _))
  | readGate z x u =>
    exact layer_gate_loc F HV s _ _ _ h.2.1
      (gate_pos F HV s _ _ _ _ (gateRead_loc F HV s _ _ h.2.2))
  | rewindGate z x u =>
    exact layer_gate_loc F HV s _ _ _ h.2.1
      (gate_pos F HV s _ _ _ _ (gateRewind_loc F HV s _ _ h.2.2))
  | putGate z x =>
    exact layer_gate_loc F HV s _ _ _ h.2
      (gate_pos F HV s _ _ _ _ (gatePut_loc F HV s _))
  | rewindDest z u=>exact ⟨u,rfl,rfl,h.2⟩
  | swap z=>exact ⟨M.add g M.zero,rfl,M.zero,rfl,rfl,onePos F HV s⟩

theorem outer_loc_all (g d : M.Num) (S : Slot M) (h : SlotWell M g d S) :
    Located M (streamBands M g d) (slotAddr M g S) (outerTag M S) (outerVal M g S) := by
  cases S with
  | load x => exact ⟨rfl,h⟩
  | rewindInit x => exact ⟨x,rfl,rfl,h⟩
  | beginGate z x =>
    exact layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ _ _ (layer_loc_all F HV s g d (.beginGate z x) h rfl))
  | readGate z x u =>
    exact layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ _ _ (layer_loc_all F HV s g d (.readGate z x u) h rfl))
  | rewindGate z x u =>
    exact layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ _ _ (layer_loc_all F HV s g d (.rewindGate z x u) h rfl))
  | putGate z x =>
    exact layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ _ _ (layer_loc_all F HV s g d (.putGate z x) h rfl))
  | rewindDest z u =>
    exact layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ _ _ (layer_loc_all F HV s g d (.rewindDest z u) h rfl))
  | swap z =>
    exact layer_loc F HV s _ _ _ _ h
      (located_bound F HV s _ _ _ _ (layer_loc_all F HV s g d (.swap z) h rfl))

omit F HV s in
theorem outerVal_layer (g : M.Num) (S : Slot M) (h : outerTag M S=2) :
    outerVal M g S=M.add (M.mul (row M S) (layerSize M g)) (layerOff M g S) := by
  cases S <;> simp_all [outerTag,outerVal]

omit F HV s in
theorem layerVal_gate (g : M.Num) (S : Slot M) (h : layerTag M S=0) :
    layerVal M g S=gateAddr M g (gate M S) (gateOff M g S) := by
  cases S <;> simp_all [layerVal,layerTag]

omit F HV s in
theorem full_key_unique (S R : Slot M) (ht : outerTag M S=outerTag M R)
    (hl : layerTag M S=layerTag M R) (hg : gateTag M S=gateTag M R)
    (hz : row M S=row M R) (hx : gate M S=gate M R) (hu : leaf M S=leaf M R) : S=R := by
  cases S <;> cases R <;> simp_all [outerTag,layerTag,gateTag,row,gate,leaf]

theorem slot_injective (g d : M.Num) (S R : Slot M) (hs : SlotWell M g d S) (hr : SlotWell M g d R)
    (h : slotAddr M g S=slotAddr M g R) : S=R := by
  have a := outer_loc_all F HV s g d S hs
  have b := outer_loc_all F HV s g d R hr
  rw [←h] at b
  obtain ⟨ht,hv⟩ := located_unique F HV s _ _ _ _ _ _ a b
  by_cases houter:outerTag M S=2
  · have houterR : outerTag M R=2 := ht.symm.trans houter
    have aa := layer_loc_all F HV s g d S hs houter
    have bb := layer_loc_all F HV s g d R hr houterR
    rw [outerVal_layer g S houter,outerVal_layer g R houterR] at hv
    obtain ⟨hz,hj⟩ := rect_unique_general F HV s _ _ _ _ _
      (located_bound F HV s _ _ _ _ aa) (located_bound F HV s _ _ _ _ bb) hv
    rw [←hj] at bb
    obtain ⟨hl,hk⟩ := located_unique F HV s _ _ _ _ _ _ aa bb
    by_cases hgate : layerTag M S=0
    · have hgateR : layerTag M R=0 := hl.symm.trans hgate
      have aaa := gate_loc_all F HV s g d S hs houter hgate
      have bbb := gate_loc_all F HV s g d R hr houterR hgateR
      rw [layerVal_gate g S hgate,layerVal_gate g R hgateR] at hk
      unfold gateAddr at hk
      obtain ⟨hx,ho⟩ := rect_unique_general F HV s _ _ _ _ _
        (located_bound F HV s _ _ _ _ aaa) (located_bound F HV s _ _ _ _ bbb) hk
      rw [←ho] at bbb
      obtain ⟨hg,hu⟩ := located_unique F HV s _ _ _ _ _ _ aaa bbb
      exact full_key_unique S R ht hl hg hz hx hu
    · cases S <;> cases R <;> simp_all [outerTag,layerTag,row,layerVal]
  · cases S <;> cases R <;> simp_all [outerTag,outerVal]

#print axioms gate_loc_all
#print axioms layer_loc_all
#print axioms outer_loc_all
#print axioms full_key_unique
#print axioms slot_injective
end ATGPaperIIIInterpreterSchedule
