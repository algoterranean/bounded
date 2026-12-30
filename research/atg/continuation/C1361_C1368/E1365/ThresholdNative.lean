import UnaryHalve
/-! Actual constant-time orientation-aware stopping test for the destructive
unary-width driver. Both marked registers and the external cursor are
preserved. Test the second unary cell, rewind to true physical origin,
then exit YES iff a further halving pass is warranted. -/
namespace ATG.PaperII.ThresholdNative1365
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.UnaryHalve1349 (cfg scanned apply_exact flipRow flipCfg flip_cfg flip_apply)
open ATG.PaperII.StatusStrip1308 (put_same iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def row (s u v:Nat):Row:=
  if s=0 then ⟨1,[u,v,1,2,1,0]⟩
  else if s=1 then ⟨2,[u,v,1,2,1,0]⟩
  else if s=2 then ⟨if u=1 then 3 else 4,[u,v,1,0,1,0]⟩
  else ⟨if s=3 then 5 else 6,[u,v,1,0,1,0]⟩

def orientedRow (mir:Bool) (s u v:Nat):Row:=if mir then flipRow (row s v u) else row s u v

def code (mir:Bool):Code:=⟨5,(List.range 180).map (fun j=>orientedRow mir (j/36) (j%9/3) (j%3))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  refine ⟨by decide +revert,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<180:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2∨j/36=3∨j/36=4:=by omega
  have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  have hv:j%3=0∨j%3=1∨j%3=2:=by omega
  cases mir <;> rcases hs with hs|hs|hs|hs|hs <;> rcases hu with hu|hu|hu <;>
    rcases hv with hv|hv|hv <;> rw [hs,hu,hv] <;> decide

theorem parser (mir:Bool):parseMarked .search (markedCode .search (code mir))=some (code mir):=serialize_exact _ _ (legal mir)

theorem actual_rule (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<5) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir) F (cfg T s h i j f g)=orientedRow mir s (f i) (g j):=by
  unfold actualRule
  rw [scanned _ _ _ _ _ _ _ hi hj]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (cfg T s h i j f g).state
      (inputSymbol F (cfg T s h i j f g).inputHead) [f i,g j]=
      s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,rowIndex,search_scans,scanCode]
    omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<180:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

def orient (mir:Bool) (c:Config):Config:=if mir then flipCfg c else c

theorem orient_step (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<5) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir)) F (orient mir (cfg T s h i j f g))=
      orient mir (applyRow .search F (cfg T s h i j f g) (row s (f i) (g j))):=by
  cases mir
  · simp only [orient,Bool.false_eq_true,if_false]
    rw [step]
    change (if s<5 then _ else _)=_
    rw [if_pos hs,actual_rule _ _ _ _ _ _ _ _ _ hi hj hs hf hg]
    rfl
  · simp only [orient,if_true,flip_cfg]
    rw [step]
    change (if s<5 then _ else _)=_
    rw [if_pos hs,actual_rule _ _ _ _ _ _ _ _ _ hj hi hs hg hf]
    change applyRow .search F (cfg T s h j i g f) (flipRow (row s (f i) (g j)))=_
    exact flip_apply _ _ _ _ _ _ _ _ _

def midState (n:Nat):Nat:=if 2≤n then 3 else 4

def exitState (n:Nat):Nat:=if 2≤n then 5 else 6

def C (mir:Bool) (T s h p n:Nat):Config:=orient mir (cfg T s h p 0 (countCell n) (countCell 0))

theorem start (mir:Bool) (F:Bits) (T h n:Nat) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 0 h 0 n)=C mir T 1 h 1 n:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 0 (countCell n 0) (countCell 0 0)=⟨1,[countCell n 0,countCell 0 0,1,2,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) hh,put_same,put_same]
  rfl

theorem advance (mir:Bool) (F:Bits) (T h n:Nat) (hT:2≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 1 h 1 n)=C mir T 2 h 2 n:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 1 (countCell n 1) (countCell 0 0)=⟨2,[countCell n 1,countCell 0 0,1,2,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) hh,put_same,put_same]
  rfl

theorem probe (mir:Bool) (F:Bits) (T h n:Nat) (hT:2≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T 2 h 2 n)=C mir T (midState n) h 1 n:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  have hRow:row 2 (countCell n 2) (countCell 0 0)=⟨midState n,[countCell n 2,countCell 0 0,1,0,1,0]⟩:=by
    by_cases hn:2≤n <;> simp [row,midState,countCell,hn]
  rw [hRow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) hh,put_same,put_same]
  rfl

theorem finish (mir:Bool) (F:Bits) (T h n:Nat) (hT:2≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir T (midState n) h 1 n)=C mir T (exitState n) h 0 n:=by
  unfold C
  have hs:midState n<5:=by unfold midState;split <;> omega
  rw [orient_step _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) hs (count_lt _ _) (count_lt _ _)]
  have hRow:row (midState n) (countCell n 1) (countCell 0 0)=⟨exitState n,[countCell n 1,countCell 0 0,1,0,1,0]⟩:=by
    by_cases hn:2≤n <;> simp [row,midState,exitState,hn]
  rw [hRow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) hh,put_same,put_same]
  rfl

theorem run (mir:Bool) (F:Bits) (T h n:Nat) (hT:2≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) 4=C mir T (exitState n) h 0 n:=by
  rw [iterate,iterate,iterate,iterate,iterate,start _ _ _ _ _ hh,advance _ _ _ _ _ hT hh,
    probe _ _ _ _ _ hT hh,finish _ _ _ _ _ hT hh]

theorem state_of (mir:Bool) (T s h p n:Nat):(C mir T s h p n).state=s:=by cases mir <;> rfl

theorem live (mir:Bool) (F:Bits) (T h n j:Nat) (hT:2≤T) (hh:h≤F.length+1) (hj:j<4):
    (iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) j).state<(code mir).q:=by
  have he:j=0∨j=1∨j=2∨j=3:=by omega
  rcases he with rfl|rfl|rfl|rfl
  · rw [iterate,state_of];change 0<5;decide
  · rw [iterate,iterate,start _ _ _ _ _ hh,state_of];change 1<5;decide
  · rw [iterate,iterate,iterate,start _ _ _ _ _ hh,advance _ _ _ _ _ hT hh,state_of];change 2<5;decide
  · rw [iterate,iterate,iterate,iterate,start _ _ _ _ _ hh,advance _ _ _ _ _ hT hh,probe _ _ _ _ _ hT hh,state_of]
    change midState n<5;unfold midState;split <;> omega

theorem first (mir:Bool) (F:Bits) (T h n B:Nat) (hT:2≤T) (hh:h≤F.length+1) (hB:4≤B):
    firstTerminal (step .search (some (code mir)) F) (code mir).q (C mir T 0 h 0 n) B=some 4:=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>live mir F T h n j hT hh hj⟩
  rw [run _ _ _ _ _ hT hh,state_of]
  change 5≤exitState n
  unfold exitState;split <;> omega

theorem yes_exact (mir:Bool) (F:Bits) (T h n:Nat) (hT:2≤T) (hh:h≤F.length+1):
    (iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) 4).state=(code mir).q ↔ 2≤n:=by
  rw [run _ _ _ _ _ hT hh,state_of]
  change exitState n=5 ↔ 2≤n
  by_cases hn:2≤n <;> simp [exitState,hn]

def control (mir:Bool) (F:Bits) (T h n:Nat):Bool:=
  decide (iterate (step .search (some (code mir)) F) (C mir T 0 h 0 n) 4=C mir T (exitState n) h 0 n) &&
  decide (firstTerminal (step .search (some (code mir)) F) (code mir).q (C mir T 0 h 0 n) 8=some 4)
example:control false [] 2 0 0=true:=by native_decide
example:control false [true] 2 1 1=true:=by native_decide
example:control false [false,true] 2 2 2=true:=by native_decide
example:control false [] 17 0 16=true:=by native_decide
example:control true [] 2 0 0=true:=by native_decide
example:control true [true] 2 1 1=true:=by native_decide
example:control true [false,true] 2 2 2=true:=by native_decide
example:control true [] 17 0 16=true:=by native_decide
#print axioms legal
#print axioms orient_step
#print axioms run
#print axioms first
#print axioms yes_exact
end ATG.PaperII.ThresholdNative1365
