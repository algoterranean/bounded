import PaperIConventionalForward

/-! Actual reverse pass on the same six-track columns. Left-directed
flags take the old flag from the next column, other flags and every
payload stay unchanged. Origin-clamped directions are normalized before
the pass. A pair of marks outside the left grid can be recognized at the
flag phase (payload marks alone are data). -/
namespace PaperI.ConventionalTrack
open PNP.TM PNP.TM.SegmentScan
noncomputable section
set_option maxHeartbeats 800000

def retreat (j : Fin 6) : Fin 6 := ⟨(j.val+5)%6,Nat.mod_lt _ (by decide)⟩

def backFlag (L : Carry) (c:Carry) (j:Fin 6) (old:Bool) : Bool :=
  if L j then c j else old

def backFlagAction (L:Carry) (c:Carry) (j:Fin 6) (old:Bool) : Transition (Fintype.card FwdState) :=
  ⟨.running (fwdState (remember c j old) (retreat j) 0),bitToSymbol (backFlag L c j old),.left⟩

def backAction (L:Carry) (c:Carry) (j:Fin 6) (p:Fin 4) (s:Symbol) : Transition (Fintype.card FwdState) :=
  if p=0 then ⟨.running (fwdState c j 1),s,.left⟩
  else if p=1 then
    match s with
    | .zero=>backFlagAction L c j false
    | .one=>backFlagAction L c j true
    | .mark=>if j=5 then ⟨.running (fwdState c j 3),s,.stay⟩ else ⟨.halted .reject,s,.stay⟩
    | .blank=>⟨.halted .reject,s,.stay⟩
  else ⟨.halted .accept,s,.stay⟩

def backMachine (L:Carry) : TM (Fintype.card FwdState) where
  start:=fwdState (fun _=>false) 5 0
  transition q s:=let (c,j,p):=packFwd.symm q;backAction L c j p s

theorem back_transition (L:Carry) (c:Carry) (j:Fin 6) (p:Fin 4) (s:Symbol) :
    (backMachine L).transition (fwdState c j p) s=backAction L c j p s := by
  simp [backMachine,fwdState]

def backSlot (L:Carry) (c:Carry) (j:Fin 6) (x:Slot) : Slot :=
  ⟨backFlag L c j x.flag,x.value⟩

theorem back_pair (L:Carry) (c:Carry) (j:Fin 6) (x:Slot) (left right:List Symbol) :
    steps (backMachine L) ⟨.running (fwdState c j 0),fromLeft ((slotSymbols x).reverse++left) right⟩ 2 =
      ⟨.running (fwdState (remember c j x.flag) (retreat j) 0),fromLeft left (slotSymbols (backSlot L c j x)++right)⟩ := by
  obtain ⟨b,v⟩:=x
  let s:=PNP.Intuitionistic.SATArithmetic.BlockMachine.symbolOfCode v
  have h0:=step_fromLeft (backMachine L) (fwdState c j 0) s s
    (.running (fwdState c j 1)) (bitToSymbol b::left) right (by rw [back_transition];rfl)
  have h1:=step_fromLeft (backMachine L) (fwdState c j 1) (bitToSymbol b)
    (bitToSymbol (backFlag L c j b)) (.running (fwdState (remember c j b) (retreat j) 0))
    left (s::right) (by cases b <;> simp [back_transition,backAction,backFlagAction,bitToSymbol])
  change PNP.TM.step _ (PNP.TM.step _ ⟨.running (fwdState c j 0),fromLeft (s::bitToSymbol b::left) right⟩)=_
  rw [h0,h1]
  rfl

def backColumn (L:Carry) (c:Carry) (B:Column) : Column :=
  fun j=>backSlot L c j (B j)

theorem back_column (L:Carry) (c:Carry) (B:Column) (left right:List Symbol) :
    steps (backMachine L) ⟨.running (fwdState c 5 0),fromLeft ((columnSymbols B).reverse++left) right⟩ 12 =
      ⟨.running (fwdState (fwdNext B) 5 0),fromLeft left (columnSymbols (backColumn L c B)++right)⟩ := by
  let c1:=remember c 5 (B 5).flag
  let c2:=remember c1 4 (B 4).flag
  let c3:=remember c2 3 (B 3).flag
  let c4:=remember c3 2 (B 2).flag
  let c5:=remember c4 1 (B 1).flag
  let c6:=remember c5 0 (B 0).flag
  let p:=backColumn L c B
  have hm:c6=fwdNext B:=by
    funext j
    fin_cases j <;> simp [c6,c5,c4,c3,c2,c1,remember,fwdNext]
  have hx1:backSlot L c1 4 (B 4)=p 4:=by
    simp [c1,p,backColumn,backSlot,backFlag,remember]
  have hx2:backSlot L c2 3 (B 3)=p 3:=by
    simp [c2,c1,p,backColumn,backSlot,backFlag,remember]
  have hx3:backSlot L c3 2 (B 2)=p 2:=by
    simp [c3,c2,c1,p,backColumn,backSlot,backFlag,remember]
  have hx4:backSlot L c4 1 (B 1)=p 1:=by
    simp [c4,c3,c2,c1,p,backColumn,backSlot,backFlag,remember]
  have hx5:backSlot L c5 0 (B 0)=p 0:=by
    simp [c5,c4,c3,c2,c1,p,backColumn,backSlot,backFlag,remember]
  have h0:=back_pair L c 5 (B 5) ((slotSymbols (B 4)).reverse++((slotSymbols (B 3)).reverse++((slotSymbols (B 2)).reverse++((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++(left)))))) (right)
  have h1:=back_pair L c1 4 (B 4) ((slotSymbols (B 3)).reverse++((slotSymbols (B 2)).reverse++((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++(left))))) (slotSymbols (p 5)++(right))
  have h2:=back_pair L c2 3 (B 3) ((slotSymbols (B 2)).reverse++((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++(left)))) (slotSymbols (p 4)++(slotSymbols (p 5)++(right)))
  have h3:=back_pair L c3 2 (B 2) ((slotSymbols (B 1)).reverse++((slotSymbols (B 0)).reverse++(left))) (slotSymbols (p 3)++(slotSymbols (p 4)++(slotSymbols (p 5)++(right))))
  have h4:=back_pair L c4 1 (B 1) ((slotSymbols (B 0)).reverse++(left)) (slotSymbols (p 2)++(slotSymbols (p 3)++(slotSymbols (p 4)++(slotSymbols (p 5)++(right)))))
  have h5:=back_pair L c5 0 (B 0) (left) (slotSymbols (p 1)++(slotSymbols (p 2)++(slotSymbols (p 3)++(slotSymbols (p 4)++(slotSymbols (p 5)++(right))))))
  rw [show retreat (5:Fin 6)=4 by decide] at h0
  rw [show retreat (4:Fin 6)=3 by decide,hx1] at h1
  rw [show retreat (3:Fin 6)=2 by decide,hx2] at h2
  rw [show retreat (2:Fin 6)=1 by decide,hx3] at h3
  rw [show retreat (1:Fin 6)=0 by decide,hx4] at h4
  rw [show retreat (0:Fin 6)=5 by decide,hx5] at h5
  have hh:=chain (chain (chain (chain (chain h0 h1) h2) h3) h4) h5
  change steps (backMachine L) _ 12=_ at hh
  have hc:remember c5 0 (B 0).flag=fwdNext B:=hm
  rw [hc] at hh
  simpa only [columnSymbols,List.reverse_append,List.append_assoc] using hh

def backwardGrid (L:Carry) (c:Carry) : List Column → List Column
  | []=>[]
  | B::rest=>backColumn L c B::backwardGrid L (fwdNext B) rest

theorem back_grid (L:Carry) (cols:List Column) (c:Carry) (left right:List Symbol) :
    steps (backMachine L) ⟨.running (fwdState c 5 0),fromLeft ((gridSymbols cols.reverse).reverse ++ left) right⟩ (12*cols.length) =
      ⟨.running (fwdState (finalCarry c cols) 5 0),
        fromLeft left (gridSymbols (backwardGrid L c cols).reverse++right)⟩ := by
  induction cols generalizing c right with
  | nil=>rfl
  | cons B cols ih=>
    rw [show 12*(B::cols).length=12+12*cols.length by simp;omega,steps_add]
    have hr:gridSymbols (B::cols).reverse=gridSymbols cols.reverse++columnSymbols B:=by
      simp [gridSymbols,List.reverse_cons,List.map_append,List.flatten_append]
    rw [hr,List.reverse_append,List.append_assoc,back_column,ih]
    simp [gridSymbols,backwardGrid,finalCarry,List.reverse_cons,List.map_append,List.flatten_append,List.append_assoc]

#print axioms back_transition
#print axioms back_pair
#print axioms back_column
#print axioms back_grid
end
end PaperI.ConventionalTrack
