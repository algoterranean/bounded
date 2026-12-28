import CountedCycle
/-! Reuse the raw descriptor header as a readable unary ruler. A counted
cycle additionally moves its physical input head left on every append.
The halving transition table is input-symbol neutral, proved below. -/
namespace ATG.PaperII.CursorCycle1389
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def staged (c:Config):Config:={c with inputHead:=c.inputHead-c.output.length}
def row (r:Row):Row:=⟨r.dest,r.actions.set 2 (if r.actions.getD 5 0=2 then 0 else 1)⟩
def code:Code:=⟨18,CountedCycle1381.code.rows.map row⟩

theorem legal:Legal .search code:=by
  refine ⟨by decide,by decide,?_⟩
  have ha:code.rows.all (rowOK .search code.q)=true:=by decide
  exact List.all_eq_true.mp ha

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

def oldRow (j:Nat):Row:=CountedCycle1381.code.rows.getD j (defaultRow 18)

def neutralCheck:Bool:=(List.range 648).all (fun j=>decide (oldRow j=oldRow ((j/36)*36+j%9)))

theorem neutral_checked:neutralCheck=true:=by decide

theorem neutral (j:Nat) (hj:j<648):oldRow j=oldRow ((j/36)*36+j%9):=by
  have h:decide (oldRow j=oldRow ((j/36)*36+j%9))=true:=(List.all_eq_true.mp neutral_checked) j (List.mem_range.mpr hj)
  simpa using h

theorem row_flags:CountedCycle1381.code.rows.all (fun r=>r.actions.getD 2 1==1 && (r.actions.getD 5 0==0 || r.actions.getD 5 0==2))=true:=by decide

theorem scan_exact (c:Config) (a:Nat):rowIndex .search c.state a (scannedWork .search c)=
    c.state*36+(a*9+(c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0*3+
      (c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0):=by
  simp [rowIndex,scanCode,scannedWork,tapes,List.range_succ,search_scans];omega

theorem neutral_actual (F:Bits) (c:Config) (hs:c.state<18)
    (hw:∀ a∈scannedWork .search c,a<3):
    actualRule .search CountedCycle1381.code F (staged c)=actualRule .search CountedCycle1381.code F c:=by
  let u:=(c.workCells.getD 0 []).getD (c.workHeads.getD 0 0) 0
  let v:=(c.workCells.getD 1 []).getD (c.workHeads.getD 1 0) 0
  have hscan:scannedWork .search c=[u,v]:=by simp [scannedWork,tapes,List.range_succ,u,v]
  have hu:u<3:=hw u (by rw [hscan];simp)
  have hv:v<3:=hw v (by rw [hscan];simp)
  let a:=inputSymbol F (staged c).inputHead
  let b:=inputSymbol F c.inputHead
  have ha:a<4:=inputSymbol_bound _ _
  have hb:b<4:=inputSymbol_bound _ _
  let j:=c.state*36+(a*9+u*3+v)
  let k:=c.state*36+(b*9+u*3+v)
  have hj:j<648:=by dsimp [j];omega
  have hk:k<648:=by dsimp [k];omega
  have he:(j/36)*36+j%9=(k/36)*36+k%9:=by dsimp [j,k];omega
  unfold actualRule
  rw [scan_exact,scan_exact]
  change oldRow j=oldRow k
  rw [neutral j hj,neutral k hk,he]

theorem rule_map (F:Bits) (c:Config) (hs:c.state<18)
    (hw:∀ a∈scannedWork .search c,a<3):
    actualRule .search code F (staged c)=row (actualRule .search CountedCycle1381.code F c):=by
  let j:=rowIndex .search (staged c).state (inputSymbol F (staged c).inputHead) (scannedWork .search (staged c))
  have hj:j<CountedCycle1381.code.rows.length:=by
    rw [CountedCycle1381.legal.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  rw [←neutral_actual F c hs hw]
  unfold actualRule
  change (CountedCycle1381.code.rows.map row).getD j _=row (CountedCycle1381.code.rows.getD j _)
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

theorem actual_member (F:Bits) (c:Config) (hs:c.state<18)
    (hw:∀ a∈scannedWork .search c,a<3):actualRule .search CountedCycle1381.code F c∈CountedCycle1381.code.rows:=by
  let j:=rowIndex .search c.state (inputSymbol F c.inputHead) (scannedWork .search c)
  have hj:j<CountedCycle1381.code.rows.length:=by
    rw [CountedCycle1381.legal.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  exact getD_mem hj

theorem apply_map (F:Bits) (c:Config) (r:Row) (hr:r.actions.length=6)
    (hm:r.actions.getD 2 1=1) (ha:r.actions.getD 5 0=0∨r.actions.getD 5 0=2)
    (hh:c.inputHead≤F.length+1):
    applyRow .search F (staged c) (row r)=staged (applyRow .search F c r):=by
  have hset:∀ j d:Nat,j≠2→(r.actions.set 2 (if r.actions.getD 5 0=2 then 0 else 1)).getD j d=r.actions.getD j d:=by
    intro j d hj
    simp [List.getD_eq_getElem?_getD,List.getElem?_set_ne (Ne.symm hj)]
  have h2:(r.actions.set 2 (if r.actions.getD 5 0=2 then 0 else 1)).getD 2 1=if r.actions.getD 5 0=2 then 0 else 1:=by
    simp [List.getD_eq_getElem?_getD,List.getElem?_set_self (show 2<r.actions.length by omega)]
  have h0:=hset 0 0 (by decide)
  have h1:=hset 1 0 (by decide)
  have h3:=hset 3 1 (by decide)
  have h4:=hset 4 1 (by decide)
  have h5:=hset 5 0 (by decide)
  simp only [List.getD_eq_getElem?_getD] at h0 h1 h2 h3 h4 h5 hm ha
  simp [applyRow,staged,row,tapes,List.range_succ,h0,h1,h2,h3,h4,h5,hm,appendAction,moveInput,moveHead,Nat.min_eq_right hh]
  rcases ha with ha|ha
  · simp [ha,Nat.min_eq_right (show c.inputHead-c.output.length≤F.length+1 by omega)]
  · simp [ha,Nat.min_eq_right (show c.inputHead-c.output.length-1≤F.length+1 by omega)]
    omega

theorem step_map (F:Bits) (c:Config) (hi:Inv .search (some CountedCycle1381.code) F T i c):
    step .search (some code) F (staged c)=staged (step .search (some CountedCycle1381.code) F c):=by
  by_cases hs:c.state<18
  · have hw:=inv_scanned hi
    have hr:=(rowOK_iff _ _ _).mp (CountedCycle1381.legal.2.2 _ (actual_member F c hs hw)) |>.2.1
    have flags:=(List.all_eq_true.mp row_flags) _ (actual_member F c hs hw)
    have hf:(actualRule .search CountedCycle1381.code F c).actions.getD 2 1=1 ∧
      ((actualRule .search CountedCycle1381.code F c).actions.getD 5 0=0∨(actualRule .search CountedCycle1381.code F c).actions.getD 5 0=2):=by simpa using flags
    simp only [step,show (staged c).state<code.q from hs,show c.state<CountedCycle1381.code.q from hs,if_pos]
    rw [rule_map F c hs hw,apply_map F c _ hr hf.1 hf.2 hi.2.1]
  · have h1:code.q≤(staged c).state:=by exact Nat.le_of_not_gt hs
    have h2:CountedCycle1381.code.q≤c.state:=by exact Nat.le_of_not_gt hs
    rw [terminal_frozen h1,terminal_frozen h2]

theorem iter_inv (F:Bits) (c:Config) (T i t:Nat)
    (hi:Inv .search (some CountedCycle1381.code) F T i c):
    Inv .search (some CountedCycle1381.code) F T (i+t) (iterate (step .search (some CountedCycle1381.code) F) c t):=by
  induction t with
  | zero=>simpa [iterate] using hi
  | succ t ih=>rw [iterate,show i+(t+1)=i+t+1 by omega];exact inv_step CountedCycle1381.parse ih

theorem iter_map (F:Bits) (c:Config) (T i t:Nat)
    (hi:Inv .search (some CountedCycle1381.code) F T i c):
    iterate (step .search (some code) F) (staged c) t=staged (iterate (step .search (some CountedCycle1381.code) F) c t):=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [iterate,ih,iterate,step_map F _ (iter_inv F c T i t hi)]

#print axioms neutral
#print axioms legal
#print axioms step_map
#print axioms iter_map
end ATG.PaperII.CursorCycle1389
