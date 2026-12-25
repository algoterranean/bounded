import PaperIConventionalTrackRead

/-! Actual forward physical pass on the same twelve-symbol columns.
It writes only old-head payload cells of enabled tracks and moves
right-directed flags using a six-bit carry, never moving a freshly
created marker twice. Other flags remain unchanged. Right boundary
clamping is encoded in the fixed direction mask (the actual input
sentinel mask is selected from the previous read summary). -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan
open PNP.Intuitionistic.SATArithmetic.BlockMachine
noncomputable section
set_option maxHeartbeats 800000
abbrev Carry := Fin 6 → Bool
abbrev FwdState := Carry × Fin 6 × Fin 4

structure ForwardPlan where
  right : Fin 6 → Bool
  write : Fin 6 → Bool
  value : Mem

def packFwd : FwdState ≃ Fin (Fintype.card FwdState) := Fintype.equivFin _
def fwdState (c : Carry) (j : Fin 6) (p : Fin 4) := packFwd (c,j,p)
def remember (c : Carry) (j : Fin 6) (b : Bool) : Carry := fun k=>if k=j then b else c k

def outputFlag (A : ForwardPlan) (c : Carry) (j:Fin 6) (old:Bool) : Bool :=
  if A.right j then c j else old
def outputValue (A : ForwardPlan) (j:Fin 6) (old:Bool) (s:Symbol) : Symbol :=
  if old && A.write j then symbolOfCode (A.value j) else s

def fwdFlagAction (A:ForwardPlan) (c:Carry) (j:Fin 6) (old:Bool) : Transition (Fintype.card FwdState) :=
  ⟨.running (fwdState (remember c j old) j (if old then 2 else 1)),
    bitToSymbol (outputFlag A c j old),.right⟩

def fwdAction (A:ForwardPlan) (c:Carry) (j:Fin 6) (p:Fin 4) (s:Symbol) : Transition (Fintype.card FwdState) :=
  if p=0 then
    match s with
    | .zero => fwdFlagAction A c j false
    | .one => fwdFlagAction A c j true
    | .mark => if j=0 then ⟨.running (fwdState c j 3),s,.stay⟩ else ⟨.halted .reject,s,.stay⟩
    | .blank => ⟨.halted .reject,s,.stay⟩
  else if p=1 ∨ p=2 then
    ⟨.running (fwdState c (advance j) 0),outputValue A j (p==2) s,.right⟩
  else ⟨.halted .accept,s,.stay⟩

def fwdMachine (A:ForwardPlan) : TM (Fintype.card FwdState) where
  start:=fwdState (fun _=>false) 0 0
  transition q s:=let (c,j,p):=packFwd.symm q;fwdAction A c j p s

theorem fwd_transition (A:ForwardPlan) (c:Carry) (j:Fin 6) (p:Fin 4) (s:Symbol) :
    (fwdMachine A).transition (fwdState c j p) s=fwdAction A c j p s := by
  simp [fwdMachine,fwdState]

def forwardSlot (A:ForwardPlan) (c:Carry) (j:Fin 6) (x:Slot) : Slot :=
  ⟨outputFlag A c j x.flag,if x.flag && A.write j then A.value j else x.value⟩

theorem fwd_pair (A:ForwardPlan) (c:Carry) (j:Fin 6) (x:Slot) (left rest:List Symbol) :
    steps (fwdMachine A) ⟨.running (fwdState c j 0),fromRight left (slotSymbols x++rest)⟩ 2 =
      ⟨.running (fwdState (remember c j x.flag) (advance j) 0),
        fromRight ((slotSymbols (forwardSlot A c j x)).reverse++left) rest⟩ := by
  obtain ⟨b,v⟩:=x
  have h0:=step_right (fwdMachine A) (fwdState c j 0) (bitToSymbol b)
    (bitToSymbol (outputFlag A c j b)) (.running (fwdState (remember c j b) j (if b then 2 else 1)))
    left (symbolOfCode v::rest) (by cases b <;> simp [fwd_transition,fwdAction,fwdFlagAction,bitToSymbol])
  have h1:=step_right (fwdMachine A) (fwdState (remember c j b) j (if b then 2 else 1))
    (symbolOfCode v) (outputValue A j b (symbolOfCode v))
    (.running (fwdState (remember c j b) (advance j) 0))
    (bitToSymbol (outputFlag A c j b)::left) rest
    (by cases b <;> simp [fwd_transition,fwdAction])
  change PNP.TM.step _ (PNP.TM.step _ ⟨.running (fwdState c j 0),fromRight left (bitToSymbol b::symbolOfCode v::rest)⟩)=_
  rw [h0,h1]
  simp [slotSymbols,forwardSlot,outputValue]
  split <;> rfl

def fwdNext (B:Column) : Carry := fun j=>(B j).flag
def fwdColumn (A:ForwardPlan) (c:Carry) (B:Column) : Column :=
  fun j=>forwardSlot A c j (B j)

theorem remember_coord (c:Carry) (j k:Fin 6) (b:Bool) :
    remember c j b k=if k=j then b else c k := rfl

theorem remembered_slot_unchanged (A:ForwardPlan) (c:Carry) (i j:Fin 6) (b:Bool) (x:Slot)
    (h:j≠i) : forwardSlot A (remember c i b) j x=forwardSlot A c j x := by
  simp [forwardSlot,outputFlag,remember,h]

theorem fwd_column (A:ForwardPlan) (c:Carry) (B:Column) (left rest:List Symbol) :
    steps (fwdMachine A) ⟨.running (fwdState c 0 0),fromRight left (columnSymbols B++rest)⟩ 12 =
      ⟨.running (fwdState (fwdNext B) 0 0),fromRight ((columnSymbols (fwdColumn A c B)).reverse++left) rest⟩ := by
  let c1:=remember c 0 (B 0).flag
  let c2:=remember c1 1 (B 1).flag
  let c3:=remember c2 2 (B 2).flag
  let c4:=remember c3 3 (B 3).flag
  let c5:=remember c4 4 (B 4).flag
  let c6:=remember c5 5 (B 5).flag
  let p:=fwdColumn A c B
  have hmem:c6=fwdNext B:=by
    funext j
    fin_cases j <;> simp [c6,c5,c4,c3,c2,c1,remember,fwdNext]
  have hx1:forwardSlot A c1 1 (B 1)=p 1:=by
    simp [c1,p,fwdColumn,forwardSlot,outputFlag,remember]
  have hx2:forwardSlot A c2 2 (B 2)=p 2:=by
    simp [c2,c1,p,fwdColumn,forwardSlot,outputFlag,remember]
  have hx3:forwardSlot A c3 3 (B 3)=p 3:=by
    simp [c3,c2,c1,p,fwdColumn,forwardSlot,outputFlag,remember]
  have hx4:forwardSlot A c4 4 (B 4)=p 4:=by
    simp [c4,c3,c2,c1,p,fwdColumn,forwardSlot,outputFlag,remember]
  have hx5:forwardSlot A c5 5 (B 5)=p 5:=by
    simp [c5,c4,c3,c2,c1,p,fwdColumn,forwardSlot,outputFlag,remember]
  have h0:=fwd_pair A c 0 (B 0) left
    (slotSymbols (B 1)++(slotSymbols (B 2)++(slotSymbols (B 3)++(slotSymbols (B 4)++(slotSymbols (B 5)++rest)))))
  have h1:=fwd_pair A c1 1 (B 1) ((slotSymbols (p 0)).reverse++left)
    (slotSymbols (B 2)++(slotSymbols (B 3)++(slotSymbols (B 4)++(slotSymbols (B 5)++rest))))
  have h2:=fwd_pair A c2 2 (B 2) ((slotSymbols (p 1)).reverse++((slotSymbols (p 0)).reverse++left))
    (slotSymbols (B 3)++(slotSymbols (B 4)++(slotSymbols (B 5)++rest)))
  have h3:=fwd_pair A c3 3 (B 3) ((slotSymbols (p 2)).reverse++((slotSymbols (p 1)).reverse++((slotSymbols (p 0)).reverse++left)))
    (slotSymbols (B 4)++(slotSymbols (B 5)++rest))
  have h4:=fwd_pair A c4 4 (B 4) ((slotSymbols (p 3)).reverse++((slotSymbols (p 2)).reverse++((slotSymbols (p 1)).reverse++((slotSymbols (p 0)).reverse++left))))
    (slotSymbols (B 5)++rest)
  have h5:=fwd_pair A c5 5 (B 5) ((slotSymbols (p 4)).reverse++((slotSymbols (p 3)).reverse++((slotSymbols (p 2)).reverse++((slotSymbols (p 1)).reverse++((slotSymbols (p 0)).reverse++left))))) rest
  rw [show advance (0:Fin 6)=1 by decide] at h0
  rw [show advance (1:Fin 6)=2 by decide,hx1] at h1
  rw [show advance (2:Fin 6)=3 by decide,hx2] at h2
  rw [show advance (3:Fin 6)=4 by decide,hx3] at h3
  rw [show advance (4:Fin 6)=5 by decide,hx4] at h4
  rw [show advance (5:Fin 6)=0 by decide,hx5] at h5
  have hh:=chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
  change steps (fwdMachine A) _ 12=_ at hh
  have hc:remember c5 5 (B 5).flag=fwdNext B:=hmem
  rw [hc] at hh
  simpa only [columnSymbols,List.append_assoc,List.reverse_append] using hh

def forwardGrid (A:ForwardPlan) (c:Carry) : List Column → List Column
  | []=>[]
  | B::rest=>fwdColumn A c B::forwardGrid A (fwdNext B) rest

def finalCarry (c:Carry) : List Column → Carry
  | []=>c
  | B::rest=>finalCarry (fwdNext B) rest

theorem fwd_grid (A:ForwardPlan) (cols:List Column) (c:Carry) (left rest:List Symbol) :
    steps (fwdMachine A) ⟨.running (fwdState c 0 0),fromRight left (gridSymbols cols++rest)⟩ (12*cols.length) =
      ⟨.running (fwdState (finalCarry c cols) 0 0),
        fromRight ((gridSymbols (forwardGrid A c cols)).reverse++left) rest⟩ := by
  induction cols generalizing c left with
  | nil=>rfl
  | cons B cols ih=>
    rw [show 12*(B::cols).length=12+12*cols.length by simp;omega,steps_add]
    change steps (fwdMachine A) (steps (fwdMachine A) ⟨.running (fwdState c 0 0),
      fromRight left ((columnSymbols B++gridSymbols cols)++rest)⟩ 12) _=_
    rw [List.append_assoc,fwd_column,ih]
    simp [gridSymbols,forwardGrid,finalCarry,List.reverse_append,List.append_assoc]

#print axioms fwd_transition
#print axioms fwd_pair
#print axioms remember_coord
#print axioms remembered_slot_unchanged
#print axioms fwd_column
#print axioms fwd_grid
end
end PaperI.ConventionalTrack
