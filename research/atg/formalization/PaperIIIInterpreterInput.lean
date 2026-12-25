import PaperIIIInterpreterStream
import PaperIIIGenericScanGrant

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanHost
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBarePadding ATGPaperIIICNBareTotal ATGPaperIIICNBareLaws ATGPaperIIIGenericScanGrant
open PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def blockIndex (M : Model) (g : M.Num) (S : Slot M) (k : Nat) :=
  M.add (M.mul (nv M 4) (slotAddr M g S)) (nv M k)
def streamBlocks (M : Model) (g d : M.Num) := M.mul (nv M 4) (streamSize M g d)
def EncodedStream (M : Model) (g d : M.Num) (I G E X : M.Str) : Prop :=
  M.le (M.length X) (streamBlocks M g d) ∧
    ∀ S,SlotWell M g d S→∀ k<4,(M.bit (blockIndex M g S k) X ↔ opBit (opcode M I G E S) k=true)

theorem blockIndex_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (g d : M.Num) (S : Slot M) (hS : SlotWell M g d S) (k : Nat) (hk : k<4) :
    strict M (blockIndex M g S k) (streamBlocks M g d) := by
  let F:=basic_facts M HV s
  unfold blockIndex streamBlocks
  rw [mul_comm F HV s (nv M 4) (slotAddr M g S),mul_comm F HV s (nv M 4) (streamSize M g d)]
  exact rect_inside_strict F HV s _ _ _ _ (slot_bound F HV s _ _ _ hS) (nv_strict F _ _ hk)

theorem blockIndex_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (g d : M.Num) (S R : Slot M) (hS : SlotWell M g d S) (hR : SlotWell M g d R)
    (k l : Nat) (hk : k<4) (hl : l<4) (h : blockIndex M g S k=blockIndex M g R l) : S=R ∧ k=l := by
  let F:=basic_facts M HV s
  unfold blockIndex at h
  rw [mul_comm F HV s (nv M 4) (slotAddr M g S),mul_comm F HV s (nv M 4) (slotAddr M g R)] at h
  obtain ⟨he,hkl⟩:=rect_unique_general F HV s _ _ _ _ _ (nv_strict F _ _ hk) (nv_strict F _ _ hl) h
  exact ⟨slot_injective F HV s _ _ _ _ hS hR he,(numeral_eq F _ _).mp hkl⟩

theorem encodedStream_create (M : Model) (HV : Satisfies M V0.Axiom) (g d : M.Num) (I G E : M.Str) :
    ∃ X,EncodedStream M g d I G E X := by
  let ss:=tripleStr I G E
  let F:=basic_facts M HV ss
  let n : NEnv M:=pairEnv g d
  obtain ⟨X,hL,H⟩:=comprehension_of_satisfies M HV streamBitMatrix n ss (streamBlocks M g d)
  refine ⟨X,hL,?_⟩
  intro S hs k hk
  have hN : push (blockIndex M g S k) n=opNums (blockIndex M g S k) g d := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>cases i <;> rfl
  rw [H _ (blockIndex_bound M HV ss g d S hs k hk),hN,streamBit_sem M F HV]
  constructor
  · rintro ⟨R,hR,l,hl,he,hbit⟩
    change blockIndex M g S k=blockIndex M g R l at he
    obtain ⟨rfl,rfl⟩:=blockIndex_unique M HV ss g d S R hs hR k l hk hl he
    exact hbit
  · intro hb
    exact ⟨S,hs,k,hk,rfl,hb⟩

theorem normal_gateSize (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g : M.Num) :
    gateSize M g=M.add (M.add g g) (nv M 2) := by
  let F:=basic_facts M HV s
  simp only [gateSize,gateBands,sumM,F.B3]
  rw [←add_assoc F HV s g g M.one,←add_assoc F HV s M.one (M.add g g) M.one]
  rw [add_comm F HV s M.one (M.add g g),add_assoc F HV s,←nv_one F HV s,nv_add F]

theorem normal_layerSize (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g : M.Num) :
    layerSize M g=M.add (M.mul g (gateSize M g)) (suc M g) := by
  let F:=basic_facts M HV s
  simp only [layerSize,layerBands,sumM,F.B3,suc]

theorem normal_streamSize (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g d : M.Num) :
    streamSize M g d=M.add (M.add g g) (M.mul d (layerSize M g)) := by
  let F:=basic_facts M HV s
  simp only [streamSize,streamBands,sumM,F.B3,add_assoc F HV s]

#print axioms blockIndex_bound
#print axioms blockIndex_unique
#print axioms encodedStream_create
#print axioms normal_gateSize
#print axioms normal_layerSize
#print axioms normal_streamSize
end ATGPaperIIIInterpreterSchedule
