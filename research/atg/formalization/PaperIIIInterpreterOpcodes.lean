import PaperIIIInterpreterCover
import PaperIIIGenericScanHost

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms
open PaperI.NativeFormula
open Classical
noncomputable section
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def gateSizeE (g : E) := add one (add g (add g (add one zero)))
def layerSizeE (g : E) := add (mul g (gateSizeE g)) (add g (add one zero))
def streamSizeE (g d : E) := add g (add g (add (mul d (layerSizeE g)) zero))
def gateAddrE (g x j : E) := add (mul x (gateSizeE g)) j
def layerAddrE (g z j : E) := add (add g g) (add (mul z (layerSizeE g)) j)

def trueP : P := eq zero zero
def falseP : P := PaperI.NativeFormula.not trueP
def codeEqP (c k : Nat) : P := if c=k then trueP else falseP
def codeChoiceP (c lo hi : Nat) (b : P) : P :=
  PaperI.NativeFormula.or (PaperI.NativeFormula.and (codeEqP c lo) (PaperI.NativeFormula.not b))
    (PaperI.NativeFormula.and (codeEqP c hi) b)

def casePred (k c : Nat) (j g d z x u : E) : P :=
  let B := fun a=>layerAddrE g z (gateAddrE g x a)
  match k with
  | 0=>and (lt x g) (and (eq j x) (codeChoiceP c 0 1 (bit x 0)))
  | 1=>and (lt x g) (and (eq j (add g x)) (codeEqP c 2))
  | 2=>and (lt z d) (and (lt x g) (and (eq j (B zero))
       (codeChoiceP c 3 4 (bit (pairE (succ z) x) 1))))
  | 3=>and (lt z d) (and (lt x g) (and (lt u g) (and (eq j (B (add one u)))
       (codeChoiceP c 5 6 (bit (pairE (pairE z u) x) 2)))))
  | 4=>and (lt z d) (and (lt x g) (and (lt u g) (and (eq j (B (add one (add g u)))) (codeEqP c 2))))
  | 5=>and (lt z d) (and (lt x g)
       (and (eq j (B (add one (add g (add g zero))))) (codeEqP c 7)))
  | 6=>and (lt z d) (and (lt u g) (and (eq j (layerAddrE g z (add (mul g (gateSizeE g)) u)))
       (codeEqP c 8)))
  | 7=>and (lt z d) (and (eq j (layerAddrE g z (add (mul g (gateSizeE g)) (add g zero)))) (codeEqP c 9))
  | _=>falseP

def caseSlot (M : Model) (k : Nat) (z x u : M.Num) : Slot M :=
  match k with
  | 0=>.load x
  | 1=>.rewindInit x
  | 2=>.beginGate z x
  | 3=>.readGate z x u
  | 4=>.rewindGate z x u
  | 5=>.putGate z x
  | 6=>.rewindDest z u
  | _=>.swap z

theorem eval_codeEq (M : Model) (n : NEnv M) (ss : SEnv M) (c k depth : Nat) :
    Eval M n ss (codeEqP c k depth) ↔ c=k := by
  unfold codeEqP
  split <;> simp_all [trueP,falseP,eq,zero,PaperI.NativeFormula.not,Eval,evalTerm]

theorem eval_codeChoice (M : Model) (n : NEnv M) (ss : SEnv M) (c lo hi depth : Nat) (b : P) :
    Eval M n ss (codeChoiceP c lo hi b depth) ↔ c=(if Eval M n ss (b depth) then hi else lo) := by
  simp only [codeChoiceP,PaperI.NativeFormula.or,PaperI.NativeFormula.and,PaperI.NativeFormula.not,Eval,eval_codeEq]
  by_cases h:Eval M n ss (b depth) <;> simp [h]

theorem eval_size (M : Model) (n : NEnv M) (ss : SEnv M) (g d : E) (b : Nat) :
    evalTerm M n ss (gateSizeE g b)=gateSize M (evalTerm M n ss (g b)) ∧
    evalTerm M n ss (layerSizeE g b)=layerSize M (evalTerm M n ss (g b)) ∧
    evalTerm M n ss (streamSizeE g d b)=streamSize M (evalTerm M n ss (g b)) (evalTerm M n ss (d b)) := by
  exact ⟨rfl,rfl,rfl⟩

def tripleStr (I G E : M.Str) : SEnv M := fun i=>if i=0 then I else if i=1 then G else E

theorem casePred_sem (M : Model) (n : NEnv M) (I G W : M.Str)
    (k c b : Nat) (hk:k<8) (j g d z x u : E) :
    let ss:=tripleStr I G W
    let S:=caseSlot M k (evalTerm M n ss (z b)) (evalTerm M n ss (x b)) (evalTerm M n ss (u b))
    Eval M n ss (casePred k c j g d z x u b) ↔
      SlotWell M (evalTerm M n ss (g b)) (evalTerm M n ss (d b)) S ∧
      evalTerm M n ss (j b)=slotAddr M (evalTerm M n ss (g b)) S ∧ c=opcode M I G W S := by
  have h:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [casePred,caseSlot,SlotWell,slotAddr,layerAddr,gateAddr,gateAddrE,layerAddrE,gateSizeE,layerSizeE,
      gateSize,layerSize,gateBands,layerBands,ATGPaperIIINativePhysicalLayout.sumM,opcode,
      PaperI.NativeFormula.and,lt,eq,bit,add,mul,one,zero,succ,pairE,pairT_model,
      Eval,evalTerm,strict,tripleStr,eval_codeChoice,eval_codeEq,and_assoc,ATGPaperIIIV0Arith.suc]

def firstCases (c : Nat) (j g d z x u : E) : List P :=
  (List.range 8).map fun k=>casePred k c j g d z x u

def anyP : List P→P
  | []=>falseP
  | f::fs=>or f (anyP fs)

theorem anyP_sem (M : Model) (n : NEnv M) (ss : SEnv M) (b : Nat) (L : List P) :
    Eval M n ss (anyP L b) ↔ ∃ p∈L,Eval M n ss (p b) := by
  induction L with
  | nil=>simp [anyP,falseP,trueP,PaperI.NativeFormula.not,eq,zero,Eval,evalTerm]
  | cons p ps ih=>simp [anyP,PaperI.NativeFormula.or,Eval,ih,List.mem_cons,exists_or,or_and_right]

def opMatrix (c : Nat) : Formula :=
  let j:=free 0
  let g:=free 1
  let d:=free 2
  (existsN d fun z=>existsN g fun x=>existsN g fun u=>
      anyP (firstCases c j g d z x u)) 0

def opNums (j g d : M.Num) : NEnv M:=fun i=>if i=0 then j else if i=1 then g else d

theorem opMatrix_sem (M : Model) (j g d : M.Num) (I G E : M.Str) (c : Nat) :
    Eval M (opNums j g d) (tripleStr I G E) (opMatrix c) ↔
    ∃ z,M.le z d ∧ ∃ x,M.le x g ∧ ∃ u,M.le u g ∧ ∃ k<8,
      SlotWell M g d (caseSlot M k z x u) ∧
      j=slotAddr M g (caseSlot M k z x u) ∧ c=opcode M I G E (caseSlot M k z x u) := by
  simp only [opMatrix,existsN,free,Eval,evalTerm,push,opNums,Nat.one_ne_zero,if_true,if_false]
  constructor
  · rintro ⟨z,hz,x,hx,u,hu,H⟩
    rw [anyP_sem] at H
    obtain ⟨p,hp,hval⟩:=H
    simp only [firstCases,List.mem_map,List.mem_range] at hp
    obtain ⟨k,hk,rfl⟩:=hp
    refine ⟨z,hz,x,hx,u,hu,k,hk,?_⟩
    exact (casePred_sem M _ _ _ _ k c 3 hk _ _ _ _ _ _).mp hval
  · rintro ⟨z,hz,x,hx,u,hu,k,hk,h⟩
    refine ⟨z,hz,x,hx,u,hu,?_⟩
    rw [anyP_sem]
    refine ⟨_,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,?_⟩
    exact (casePred_sem M _ _ _ _ k c 3 hk _ _ _ _ _ _).mpr h

#print axioms eval_codeEq
#print axioms eval_codeChoice
#print axioms eval_size
#print axioms casePred_sem
#print axioms anyP_sem
#print axioms opMatrix_sem
end
end ATGPaperIIIInterpreterSchedule
