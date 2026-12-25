import PaperIIIInterpreterOpcodes
import PaperIIINativePhysicalCover

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanHost ATGPaperIIINativePhysicalCover ATGPaperIIINativePhysicalLayout
open ATGPaperIIIGenericScanRows
open ATGPaperIIINativeScanFormula
open PaperI.NativeFormula
open Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

theorem opMatrix_slot (M : Model) (F : BasicFacts M) (j g d : M.Num) (I G E : M.Str) (c : Nat) :
    Eval M (opNums j g d) (tripleStr I G E) (opMatrix c) ↔
    ∃ S,SlotWell M g d S ∧ j=slotAddr M g S ∧ c=opcode M I G E S := by
  rw [opMatrix_sem]
  constructor
  · rintro ⟨z,_,x,_,u,_,k,_,h⟩
    exact ⟨caseSlot M k z x u,h⟩
  · rintro ⟨S,h,hr,hc⟩
    cases S with
    | load x=>exact ⟨M.zero,F.B9 _,x,h.1,M.zero,F.B9 _,0,by decide,h,hr,hc⟩
    | rewindInit x=>exact ⟨M.zero,F.B9 _,x,h.1,M.zero,F.B9 _,1,by decide,h,hr,hc⟩
    | beginGate z x=>exact ⟨z,h.1.1,x,h.2.1,M.zero,F.B9 _,2,by decide,h,hr,hc⟩
    | readGate z x u=>exact ⟨z,h.1.1,x,h.2.1.1,u,h.2.2.1,3,by decide,h,hr,hc⟩
    | rewindGate z x u=>exact ⟨z,h.1.1,x,h.2.1.1,u,h.2.2.1,4,by decide,h,hr,hc⟩
    | putGate z x=>exact ⟨z,h.1.1,x,h.2.1,M.zero,F.B9 _,5,by decide,h,hr,hc⟩
    | rewindDest z u=>exact ⟨z,h.1.1,M.zero,F.B9 _,u,h.2.1,6,by decide,h,hr,hc⟩
    | swap z=>exact ⟨z,h.1,M.zero,F.B9 _,M.zero,F.B9 _,7,by decide,h,hr,hc⟩

def opAt (c : Nat) (j g d : E) : P := fun b=>
  subBound (fun i=>if i=0 then j b else if i=1 then g b else d b) id (opMatrix c)

theorem opAt_sem (M : Model) (F : BasicFacts M) (n : NEnv M) (I G E : M.Str)
    (c : Nat) (j g d : PaperI.NativeFormula.E) (b : Nat) :
    Eval M n (tripleStr I G E) (opAt c j g d b) ↔
    ∃ S,SlotWell M (evalTerm M n (tripleStr I G E) (g b)) (evalTerm M n (tripleStr I G E) (d b)) S ∧
      evalTerm M n (tripleStr I G E) (j b)=slotAddr M (evalTerm M n (tripleStr I G E) (g b)) S ∧ c=opcode M I G E S := by
  unfold opAt
  rw [eval_subBound]
  have hn : subNEnv M n (tripleStr I G E) (fun i=>if i=0 then j b else if i=1 then g b else d b)=
    opNums (evalTerm M n (tripleStr I G E) (j b)) (evalTerm M n (tripleStr I G E) (g b))
      (evalTerm M n (tripleStr I G E) (d b)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [subNEnv,opNums,h0,h1]
  rw [hn]
  exact opMatrix_slot M F _ _ _ _ _ _ _

def opBit (c k : Nat) : Bool := c.testBit (3-k)
def trueOpBits (c : Nat) : List Nat := (List.range 4).filter (opBit c)
def commandCases (j g d k : E) : List P :=
  (List.range 10).map fun c=>and (fixedOne (trueOpBits c) k) (opAt c j g d)

def streamBitMatrix : Formula :=
  let i:=free 0
  let g:=free 1
  let d:=free 2
  let N:=streamSizeE g d
  (existsN N fun j=>and (lt j N) (existsN (numeral 3) fun k=>
    and (eq i (add (mul (numeral 4) j) k)) (anyP (commandCases j g d k)))) 0

theorem streamBit_sem (M : Model) (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (i g d : M.Num) (I G E : M.Str) :
    Eval M (opNums i g d) (tripleStr I G E) streamBitMatrix ↔
    ∃ S,SlotWell M g d S ∧ ∃ k<4,i=M.add (M.mul (nv M 4) (slotAddr M g S)) (nv M k) ∧
      opBit (opcode M I G E S) k=true := by
  have hsize := (eval_size M (opNums i g d) (tripleStr I G E) (free 1) (free 2) 0).2.2
  change evalTerm M (opNums i g d) (tripleStr I G E) (streamSizeE (free 1) (free 2) 0)=streamSize M g d at hsize
  simp only [streamBitMatrix,existsN,PaperI.NativeFormula.and,lt,eq,free,mul,add,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,opNums,Nat.one_ne_zero,if_true,if_false]
  rw [hsize]
  constructor
  · rintro ⟨j,_,hj,k,hk,he,H⟩
    rw [anyP_sem] at H
    obtain ⟨p,hp,hval⟩:=H
    simp only [commandCases,List.mem_map,List.mem_range] at hp
    obtain ⟨c,hc,rfl⟩:=hp
    change Eval M _ _ (fixedOne (trueOpBits c) _ 2) ∧ Eval M _ _ (opAt c _ _ _ 2) at hval
    rw [fixedOne_model,opAt_sem M F] at hval
    obtain ⟨⟨b,hb,hbe⟩,S,hS,hjS,hcS⟩:=hval
    have hkb : k=nv M b:=hbe
    have hb4 : b<4 := by simpa [trueOpBits] using (List.mem_filter.mp hb).1
    have hbt : opBit c b=true := (List.mem_filter.mp hb).2
    change j=slotAddr M g S at hjS
    change SlotWell M g d S at hS
    exact ⟨S,hS,b,hb4,by rw [←hjS,←hkb];exact he,by rw [←hcS];exact hbt⟩
  · rintro ⟨S,hS,k,hk,he,hbit⟩
    let j:=slotAddr M g S
    have hj:=slot_bound F HV (tripleStr I G E) g d S hS
    refine ⟨j,hj.1,hj,nv M k,nv_le F _ _ (by omega),he,?_⟩
    rw [anyP_sem]
    let c:=opcode M I G E S
    refine ⟨_,List.mem_map.mpr ⟨c,List.mem_range.mpr (opcode_range I G E S),rfl⟩,?_⟩
    change Eval M _ _ (fixedOne (trueOpBits c) _ 2) ∧ Eval M _ _ (opAt c _ _ _ 2)
    rw [fixedOne_model,opAt_sem M F]
    refine ⟨⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,hbit⟩,rfl⟩,S,hS,rfl,rfl⟩

#print axioms opMatrix_slot
#print axioms opAt_sem
#print axioms streamBit_sem
end
end ATGPaperIIIInterpreterSchedule
