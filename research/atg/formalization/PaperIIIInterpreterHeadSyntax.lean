import PaperIIIInterpreterHeadGeometry
import PaperIIIInterpreterOpcodes

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open PaperI.NativeFormula
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000

def headCasePred (k : Nat) (j g d p q z x u : E) : P :=
  let B := fun a=>layerAddrE g z (gateAddrE g x a)
  match k with
  | 0=>and (lt x g) (and (eq j x) (and (eq p x) (eq q zero)))
  | 1=>and (lt x g) (and (eq j (add g x)) (and (eq (add p x) g) (eq q zero)))
  | 2=>and (lt z d) (and (lt x g) (and (eq j (B zero)) (and (eq p zero) (eq q x))))
  | 3=>and (lt z d) (and (lt x g) (and (lt u g) (and (eq j (B (add one u))) (and (eq p u) (eq q x)))))
  | 4=>and (lt z d) (and (lt x g) (and (lt u g) (and (eq j (B (add one (add g u)))) (and (eq (add p u) g) (eq q x)))))
  | 5=>and (lt z d) (and (lt x g)
       (and (eq j (B (add one (add g (add g zero))))) (and (eq p zero) (eq q x))))
  | 6=>and (lt z d) (and (lt u g) (and (eq j (layerAddrE g z (add (mul g (gateSizeE g)) u)))
       (and (eq p zero) (eq (add q u) g))))
  | 7=>and (lt z d) (and (eq j (layerAddrE g z (add (mul g (gateSizeE g)) (add g zero)))) (and (eq p zero) (eq q zero)))
  | _=>falseP

theorem headCase_sem (M : Model) (n : NEnv M) (s : SEnv M)
    (k b : Nat) (hk:k<8) (j g d p q z x u : E) :
    let S:=caseSlot M k (evalTerm M n s (z b)) (evalTerm M n s (x b)) (evalTerm M n s (u b))
    Eval M n s (headCasePred k j g d p q z x u b) ↔
      SlotWell M (evalTerm M n s (g b)) (evalTerm M n s (d b)) S ∧
      evalTerm M n s (j b)=slotAddr M (evalTerm M n s (g b)) S ∧
      SlotHeads M (evalTerm M n s (g b)) S (evalTerm M n s (p b)) (evalTerm M n s (q b)) := by
  have h:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7:=by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [headCasePred,caseSlot,SlotHeads,SlotWell,slotAddr,layerAddr,gateAddr,gateAddrE,layerAddrE,gateSizeE,layerSizeE,
      gateSize,layerSize,gateBands,layerBands,ATGPaperIIINativePhysicalLayout.sumM,
      PaperI.NativeFormula.and,lt,eq,add,mul,one,zero,Eval,evalTerm,strict,and_assoc]

def headCases (j g d p q z x u : E) : List P :=
  (List.range 8).map fun k=>headCasePred k j g d p q z x u
def planMatrix : Formula :=
  let j:=free 0; let g:=free 1; let d:=free 2; let p:=free 3; let q:=free 4
  (or (existsN d fun z=>existsN g fun x=>existsN g fun u=>anyP (headCases j g d p q z x u))
    (and (eq j (streamSizeE g d)) (and (eq p zero) (eq q zero)))) 0

def planNums (j g d p q : M.Num) : NEnv M:=
  fun i=>if i=0 then j else if i=1 then g else if i=2 then d else if i=3 then p else q

theorem planMatrix_sem (M : Model) (F : BasicFacts M) (s : SEnv M) (j g d p q : M.Num) :
    Eval M (planNums j g d p q) s planMatrix ↔ HeadPlan M g d j p q := by
  simp only [planMatrix,existsN,PaperI.NativeFormula.or,PaperI.NativeFormula.and,eq,free,zero,Eval,evalTerm,push,
    planNums,Nat.one_ne_zero,if_true,if_false,HeadPlan]
  constructor
  · rintro (⟨z,hz,x,hx,u,hu,H⟩|H)
    · rw [anyP_sem] at H
      obtain ⟨v,hv,hval⟩:=H
      simp only [headCases,List.mem_map,List.mem_range] at hv
      obtain ⟨k,hk,rfl⟩:=hv
      have he:SlotWell M g d (caseSlot M k z x u) ∧ j=slotAddr M g (caseSlot M k z x u) ∧
        SlotHeads M g (caseSlot M k z x u) p q := (headCase_sem M _ _ k 3 hk _ _ _ _ _ _ _ _).mp hval
      exact Or.inl ⟨caseSlot M k z x u,he.1,he.2.1.symm,he.2.2⟩
    · exact Or.inr H
  · rintro (⟨S,hS,he,hp⟩|H)
    · left
      have hex : ∃ z,M.le z d ∧ ∃ x,M.le x g ∧ ∃ u,M.le u g ∧ ∃ k<8,
          caseSlot M k z x u=S := by
        cases S with
        | load x=>exact ⟨M.zero,F.B9 _,x,hS.1,M.zero,F.B9 _,0,by decide,rfl⟩
        | rewindInit x=>exact ⟨M.zero,F.B9 _,x,hS.1,M.zero,F.B9 _,1,by decide,rfl⟩
        | beginGate z x=>exact ⟨z,hS.1.1,x,hS.2.1,M.zero,F.B9 _,2,by decide,rfl⟩
        | readGate z x u=>exact ⟨z,hS.1.1,x,hS.2.1.1,u,hS.2.2.1,3,by decide,rfl⟩
        | rewindGate z x u=>exact ⟨z,hS.1.1,x,hS.2.1.1,u,hS.2.2.1,4,by decide,rfl⟩
        | putGate z x=>exact ⟨z,hS.1.1,x,hS.2.1,M.zero,F.B9 _,5,by decide,rfl⟩
        | rewindDest z u=>exact ⟨z,hS.1.1,M.zero,F.B9 _,u,hS.2.1,6,by decide,rfl⟩
        | swap z=>exact ⟨z,hS.1,M.zero,F.B9 _,M.zero,F.B9 _,7,by decide,rfl⟩
      obtain ⟨z,hz,x,hx,u,hu,k,hk,rfl⟩:=hex
      refine ⟨z,hz,x,hx,u,hu,?_⟩
      rw [anyP_sem]
      refine ⟨_,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,?_⟩
      exact (headCase_sem M _ _ k 3 hk _ _ _ _ _ _ _ _).mpr ⟨hS,he.symm,hp⟩
    · exact Or.inr H

def planAtP (j g d p q : E) : P := fun b=>
  subBound (fun i=>if i=0 then j b else if i=1 then g b else if i=2 then d b else if i=3 then p b else q b) id planMatrix

theorem planAt_sem (M : Model) (F : BasicFacts M) (n : NEnv M) (s : SEnv M)
    (j g d p q : E) (b : Nat) :
    Eval M n s (planAtP j g d p q b) ↔
      HeadPlan M (evalTerm M n s (g b)) (evalTerm M n s (d b)) (evalTerm M n s (j b))
        (evalTerm M n s (p b)) (evalTerm M n s (q b)) := by
  rw [planAtP,eval_subBound]
  have hn : subNEnv M n s (fun i=>if i=0 then j b else if i=1 then g b else if i=2 then d b else if i=3 then p b else q b)=
    planNums (evalTerm M n s (j b)) (evalTerm M n s (g b)) (evalTerm M n s (d b))
      (evalTerm M n s (p b)) (evalTerm M n s (q b)) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;> by_cases h3:i=3 <;>
      simp [subNEnv,planNums,h0,h1,h2,h3]
  rw [hn]
  exact planMatrix_sem M F s _ _ _ _ _

def headInvNums (g d n T : M.Num) : NEnv M :=
  fun i=>if i=0 then g else if i=1 then d else if i=2 then n else T
def headInvFormula : Formula :=
  let j:=free 0; let g:=free 1; let d:=free 2; let n:=free 3; let T:=free 4
  (existsN g fun p=>existsN g fun q=>and (planAtP j g d p q)
    (and (cmdHeadP false n T j p) (cmdHeadP true n T j q))) 0

theorem headInv_sem (M : Model) (F : BasicFacts M) (g d n T j : M.Num) (W : M.Str) :
    Eval M (push j (headInvNums g d n T)) (fun _=>W) headInvFormula ↔
      ∃ p,M.le p g ∧ ∃ q,M.le q g ∧ HeadPlan M g d j p q ∧
        CmdHead M false n T W j p ∧ CmdHead M true n T W j q := by
  simp only [headInvFormula,existsN,PaperI.NativeFormula.and,Eval,planAt_sem M F,cmdHead_sem,free,evalTerm,push,
    headInvNums,Nat.one_ne_zero,if_true,if_false,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,show (3:Nat)≠0 by decide,show (3:Nat)≠1 by decide,show (3:Nat)≠2 by decide]

#print axioms headCase_sem
#print axioms planMatrix_sem
#print axioms planAt_sem
#print axioms headInv_sem
end ATGPaperIIIInterpreterSchedule
