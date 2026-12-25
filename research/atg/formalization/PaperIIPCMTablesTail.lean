import PaperIIPCMIdentity
import PaperIIPCMClockSplice
/-! Literal native suffix emitter for the existing nested list-table code.
One true bit is appended per actual input symbol, including the left
origin and right sentinel. The two physical work tapes/heads stay
unchanged. Thus the exact n+2 nested markers are emitted from the input
length itself, not from a supplied count. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesTail
open PaperI.Native Loader
open PCMClockSplice (Good read_good)
open PCMCutoff (iter)
def row (a w v:Nat):Row:=
  if a=3 then ⟨1,[w,v,1,1,1,2]⟩ else ⟨0,[w,v,2,1,1,2]⟩
def code:Code:=⟨1,(List.range 36).map fun j=>row (j/9) (j%9/3) (j%3)⟩
theorem row_legal (a w v:Nat) (hw:w<3) (hv:v<3):rowOK .search 1 (row a w v)=true:=by
  unfold row
  split <;> apply (rowOK_iff _ _ _).mpr <;> simp [fields,hw,hv]
theorem code_legal:Legal .search code:=by
  refine ⟨Nat.one_pos,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  exact row_legal _ _ _ (by omega) (by omega)
def cfg (s h k l:Nat) (A B:List Nat) (out:Word):Config:=⟨s,h,[k,l],[A,B],out⟩
theorem actual_row (F:Word) (h k l:Nat) (A B:List Nat) (out:Word)
    (hw:A.getD k 0<3) (hv:B.getD l 0<3) :
    actualRule .search code F (cfg 0 h k l A B out)=row (inputSymbol F h) (A.getD k 0) (B.getD l 0) := by
  let a:=inputSymbol F h
  let w:=A.getD k 0
  let v:=B.getD l 0
  have ha:=inputSymbol_bound F h
  have hi:a*9+w*3+v<36:=by omega
  have hd:(a*9+w*3+v)/9=a:=by omega
  have hh:(a*9+w*3+v)%9/3=w:=by omega
  have hz:(a*9+w*3+v)%3=v:=by omega
  have hscan:scannedWork .search (cfg 0 h k l A B out)=[w,v]:=by
    simp [scannedWork,cfg,tapes,List.range_succ,w,v]
  unfold actualRule
  rw [hscan]
  simp only [cfg,rowIndex,search_scans,scanCode,List.foldl_cons,List.foldl_nil,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
  rw [show 3*(3*inputSymbol F h+w)+v=a*9+w*3+v by omega]
  change ((List.range 36).map fun j=>row (j/9) (j%9/3) (j%3)).getD (a*9+w*3+v) _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi,Option.map_some,Option.getD_some,hd,hh,hz]
  rfl
theorem tick (F:Word) (h k l:Nat) (A B:List Nat) (out:Word)
    (hA:Good A) (hB:Good B) (hh:h≤F.length+1) :
    step .search (some code) F (cfg 0 h k l A B out)=
    cfg (if inputSymbol F h=3 then 1 else 0)
      (if inputSymbol F h=3 then h else min (F.length+1) (h+1)) k l A B (out++[true]) := by
  unfold step
  change applyRow .search F _ (actualRule .search code F _)=_
  rw [actual_row _ _ _ _ _ _ _ (read_good _ _ hA) (read_good _ _ hB)]
  by_cases ha:inputSymbol F h=3
  · simp [row,ha,applyRow,cfg,tapes,List.range_succ,moveInput,moveHead,hh,appendAction]
  · simp [row,ha,applyRow,cfg,tapes,List.range_succ,moveInput,moveHead,hh,appendAction]
theorem rep_tail (n:Nat):List.replicate (n+1) true=List.replicate n true++[true]:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change true::List.replicate (n+1) true=true::(List.replicate n true++[true])
    rw [ih]
theorem scan (F:Word) (k l n:Nat) (A B:List Nat) (out:Word)
    (hA:Good A) (hB:Good B) (hn:n≤F.length+1) :
    iter (step .search (some code) F) (cfg 0 0 k l A B out) n=
      cfg 0 n k l A B (out++List.replicate n true) := by
  induction n with
  | zero=>simp [iter]
  | succ n ih=>
    rw [iter,ih (by omega),tick _ _ _ _ _ _ _ hA hB (by omega)]
    have ha:inputSymbol F n≠3:=by
      by_cases h0:n=0
      · simp [inputSymbol,h0]
      · have hh:n≤F.length:=by omega
        simp [inputSymbol,h0,hh,bitNat]
        split <;> decide
    simp [ha,Nat.min_eq_right (show n+1≤F.length+1 by omega),rep_tail n,List.append_assoc]

theorem exact_tail (F:Word) (k l:Nat) (A B:List Nat) (out:Word)
    (hA:Good A) (hB:Good B) :
    iter (step .search (some code) F) (cfg 0 0 k l A B out) (F.length+2)=
      cfg 1 (F.length+1) k l A B (out++List.replicate (F.length+2) true) := by
  rw [show F.length+2=F.length+1+1 by omega,iter,scan _ _ _ _ _ _ _ hA hB (by omega),
    tick _ _ _ _ _ _ _ hA hB (by omega)]
  rw [rep_tail (F.length+1)]
  simp [inputSymbol,List.append_assoc]

#print axioms row_legal
#print axioms code_legal
#print axioms actual_row
#print axioms tick
#print axioms rep_tail
#print axioms scan
#print axioms exact_tail
end ATG.PaperII.PCMTablesTail
