import PulseArithmetic
/-! Actual readable-width cleanup with physical mode retention. Restore
all binary data trits to unary 1, then write mode into the other tape's
cell 1, after rewinding using its still unique origin marker. -/
namespace ATG.PaperII.ModeCleanup1422
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (clear clear_at clear_lt clear_next clear_zero)
open ATG.PaperII.PulseArithmetic1405 (cell cell_lt)
open ATG.PaperII.UnaryHalve1349 (cfg scanned flipRow flip_cfg marker_iff)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.StatusStrip1308 (put put_same iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def flag (mode:Bool):Nat:=if mode then 2 else 1

def aux (mode:Bool):Nat→Nat:=put (countCell 1) 1 (flag mode)

def row0 (mode:Bool) (s u v:Nat):Row:=
  if s=0 then ⟨1,[u,v,1,2,2,0]⟩
  else if s=1 then
    if u=0 then ⟨2,[u,v,1,0,0,0]⟩ else ⟨1,[1,v,1,2,2,0]⟩
  else if s=2 then
    if v=2 then ⟨3,[u,v,1,1,2,0]⟩ else ⟨2,[u,v,1,0,0,0]⟩
  else ⟨4,[u,flag mode,1,1,0,0]⟩

def row (mir mode:Bool) (s u v:Nat):Row:=if mir then flipRow (row0 mode s v u) else row0 mode s u v

def code (mir mode:Bool):Code:=⟨4,(List.range 144).map (fun j=>row mir mode (j/36) (j%9/3) (j%3))⟩

theorem legal (mir mode:Bool):Legal .search (code mir mode):=by
  refine ⟨by change 0<4;decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<144:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2∨j/36=3:=by omega
  have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  have hv:j%3=0∨j%3=1∨j%3=2:=by omega
  cases mir <;> cases mode <;> rcases hs with hs|hs|hs|hs <;> rcases hu with hu|hu|hu <;>
    rcases hv with hv|hv|hv <;> rw [hs,hu,hv] <;> decide

theorem parse (mir mode:Bool):parseMarked .search (markedCode .search (code mir mode))=some (code mir mode):=serialize_exact _ _ (legal mir mode)

def C (mir:Bool) (T s h p r:Nat) (f g:Nat→Nat) (o:Bits):Config:=out (orient mir (cfg T s h p r f g)) o

theorem rule_exact (mir mode:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir mode) F (out (cfg T s h i j f g) o)=row mir mode s (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (cfg T s h i j f g) o)=[f i,g j]:=by
    change scannedWork .search (cfg T s h i j f g)=[f i,g j]
    exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (cfg T s h i j f g) o).state (inputSymbol F (out (cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<144:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem orient_step (mir mode:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir mode)) F (out (orient mir (cfg T s h i j f g)) o)=
      applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow (row0 mode s (f i) (g j)) else row0 mode s (f i) (g j)):=by
  cases mir
  · simp only [orient,if_false,Bool.false_eq_true]
    rw [step]
    change (if s<4 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ _ hi hj hs hf hg];rfl
  · simp only [orient,if_true,flip_cfg]
    rw [step]
    change (if s<4 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ _ hj hi hs hg hf];rfl

theorem cell_nonblank (bs:Bits) (k:Nat) (hk:k<bs.length):cell bs (k+1)≠0:=by
  simp [cell,List.getElem?_eq_getElem hk];split <;> decide

theorem cell_blank (bs:Bits):cell bs (bs.length+1)=0:=by simp [cell]

theorem clear_all (bs:Bits):clear (cell bs) bs.length=countCell bs.length:=by
  funext j
  by_cases hz:j=0
  · subst j;rfl
  · by_cases hj:j≤bs.length
    · simp [clear,countCell,hz,hj,show 0<j by omega]
    · simp [clear,countCell,cell,hz,hj,show ¬j-1<bs.length by omega,List.getElem?_eq_none (by omega : bs.length≤j-1)]

theorem start (mir mode:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hh:h≤F.length+1):
    step .search (some (code mir mode)) F (C mir T 0 h 0 0 (cell bs) (countCell 1) o)=C mir T 1 h 1 1 (cell bs) (countCell 1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (cell_lt _ _) (count_lt _ _)]
  rw [show row0 mode 0 (cell bs 0) (countCell 1 0)=⟨1,[cell bs 0,countCell 1 0,1,2,2,0]⟩ by rfl,
    SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem scan_step (mir mode:Bool) (F:Bits) (T h k:Nat) (bs o:Bits) (hk:k<bs.length) (hT:k+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir mode)) F (C mir T 1 h (k+1) (k+1) (clear (cell bs) k) (countCell 1) o)=C mir T 1 h (k+2) (k+2) (clear (cell bs) (k+1)) (countCell 1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (clear_lt _ _ _ (cell_lt _)) (count_lt _ _),clear_at]
  rw [show row0 mode 1 (cell bs (k+1)) (countCell 1 (k+1))=⟨1,[1,countCell 1 (k+1),1,2,2,0]⟩ by simp [row0,cell_nonblank bs k hk],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hT,clear_next,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem scan_all (mir mode:Bool) (F:Bits) (T h k:Nat) (bs o:Bits) (hk:k≤bs.length) (hT:bs.length+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir mode)) F) (C mir T 1 h 1 1 (cell bs) (countCell 1) o) k=C mir T 1 h (k+1) (k+1) (clear (cell bs) k) (countCell 1) o:=by
  induction k with
  | zero=>simp [iterate,clear_zero]
  | succ k ih=>rw [iterate,ih (by omega),scan_step _ _ _ T h k bs o (by omega) (by omega) hh]

theorem sentinel (mir mode:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir mode)) F (C mir T 1 h (bs.length+1) (bs.length+1) (clear (cell bs) bs.length) (countCell 1) o)=C mir T 2 h bs.length bs.length (countCell bs.length) (countCell 1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (clear_lt _ _ _ (cell_lt _)) (count_lt _ _),clear_all]
  have hc:countCell bs.length (bs.length+1)=0:=by simp [countCell]
  rw [show row0 mode 1 (countCell bs.length (bs.length+1)) (countCell 1 (bs.length+1))=⟨2,[countCell bs.length (bs.length+1),countCell 1 (bs.length+1),1,0,0,0]⟩ by simp [row0,hc],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hT,put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem rewind_step (mir mode:Bool) (F:Bits) (T h p w:Nat) (o:Bits) (hp:0<p) (hT:p≤T) (hh:h≤F.length+1):
    step .search (some (code mir mode)) F (C mir T 2 h p p (countCell w) (countCell 1) o)=C mir T 2 h (p-1) (p-1) (countCell w) (countCell 1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ _ hT hT (by decide) (count_lt _ _) (count_lt _ _)]
  have hv:countCell 1 p≠2:=by rw [ne_eq,marker_iff];omega
  rw [show row0 mode 2 (countCell w p) (countCell 1 p)=⟨2,[countCell w p,countCell 1 p,1,0,0,0]⟩ by simp [row0,hv],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT hT,put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem rewind_all (mir mode:Bool) (F:Bits) (T h p k w:Nat) (o:Bits) (hk:k≤p) (hT:p≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir mode)) F) (C mir T 2 h p p (countCell w) (countCell 1) o) k=C mir T 2 h (p-k) (p-k) (countCell w) (countCell 1) o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),rewind_step mir mode F T h (p-k) w o (by omega) (by omega) hh];congr 1

theorem flag_entry (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hh:h≤F.length+1):
    step .search (some (code mir mode)) F (C mir T 2 h 0 0 (countCell w) (countCell 1) o)=C mir T 3 h 0 1 (countCell w) (countCell 1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row0 mode 2 (countCell w 0) (countCell 1 0)=⟨3,[countCell w 0,countCell 1 0,1,1,2,0]⟩ by rfl,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem finish (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1):
    step .search (some (code mir mode)) F (C mir T 3 h 0 1 (countCell w) (countCell 1) o)=C mir T 4 h 0 0 (countCell w) (aux mode) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hT (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row0 mode 3 (countCell w 0) (countCell 1 1)=⟨4,[countCell w 0,flag mode,1,1,0,0]⟩ by rfl,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hT,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh,aux]

theorem run (mir mode:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir mode)) F) (C mir T 0 h 0 0 (cell bs) (countCell 1) o) (2*bs.length+4)=C mir T 4 h 0 0 (countCell bs.length) (aux mode) o:=by
  let G:=step .search (some (code mir mode)) F
  let w:=bs.length
  have h0:iterate G (C mir T 0 h 0 0 (cell bs) (countCell 1) o) 1=C mir T 1 h 1 1 (cell bs) (countCell 1) o:=start mir mode F T h bs o hh
  have h1:=scan_all mir mode F T h w bs o (Nat.le_refl _) hT hh
  have h2:iterate G (C mir T 1 h (w+1) (w+1) (clear (cell bs) w) (countCell 1) o) 1=C mir T 2 h w w (countCell w) (countCell 1) o:=sentinel mir mode F T h bs o hT hh
  have h3:iterate G (C mir T 2 h w w (countCell w) (countCell 1) o) w=C mir T 2 h 0 0 (countCell w) (countCell 1) o:=by simpa using rewind_all mir mode F T h w w w o (Nat.le_refl _) (by omega) hh
  have h4:iterate G (C mir T 2 h 0 0 (countCell w) (countCell 1) o) 1=C mir T 3 h 0 1 (countCell w) (countCell 1) o:=flag_entry mir mode F T h w o hh
  have h5:iterate G (C mir T 3 h 0 1 (countCell w) (countCell 1) o) 1=C mir T 4 h 0 0 (countCell w) (aux mode) o:=finish mir mode F T h w o (by omega) hh
  change iterate G _ (2*w+4)=_
  rw [show 2*w+4=((((1+w)+1)+w)+1)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4,h5]

theorem state_of (mir:Bool) (T s h p r:Nat) (f g:Nat→Nat) (o:Bits):(C mir T s h p r f g o).state=s:=by cases mir <;> rfl

theorem live (mir mode:Bool) (F:Bits) (T h j:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1) (hj:j<2*bs.length+4):
    (iterate (step .search (some (code mir mode)) F) (C mir T 0 h 0 0 (cell bs) (countCell 1) o) j).state<4:=by
  let G:=step .search (some (code mir mode)) F
  let w:=bs.length
  have h0:iterate G (C mir T 0 h 0 0 (cell bs) (countCell 1) o) 1=C mir T 1 h 1 1 (cell bs) (countCell 1) o:=start mir mode F T h bs o hh
  have h1:=scan_all mir mode F T h w bs o (Nat.le_refl _) hT hh
  have h2:iterate G (C mir T 1 h (w+1) (w+1) (clear (cell bs) w) (countCell 1) o) 1=C mir T 2 h w w (countCell w) (countCell 1) o:=sentinel mir mode F T h bs o hT hh
  have h3:iterate G (C mir T 2 h w w (countCell w) (countCell 1) o) w=C mir T 2 h 0 0 (countCell w) (countCell 1) o:=by simpa using rewind_all mir mode F T h w w w o (Nat.le_refl _) (by omega) hh
  have h4:iterate G (C mir T 2 h 0 0 (countCell w) (countCell 1) o) 1=C mir T 3 h 0 1 (countCell w) (countCell 1) o:=flag_entry mir mode F T h w o hh
  have hj':j<2*w+4:=hj
  change (iterate G (C mir T 0 h 0 0 (cell bs) (countCell 1) o) j).state<4
  by_cases hz:j=0
  · subst j;rw [iterate,state_of];decide
  · by_cases hp:j≤w+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,scan_all mir mode F T h (j-1) bs o (by omega) hT hh,state_of];decide
    · by_cases hr:j≤2*w+2
      · let k:=j-(1+w+1)
        have hk:k≤w:=by dsimp [k];omega
        rw [show j=(1+w+1)+k by dsimp [k];omega,iterate_add,iterate_add,iterate_add,h0,h1,h2,rewind_all mir mode F T h w k w o hk (by omega) hh,state_of];decide
      · rw [show j=(((1+w)+1)+w)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4,state_of];decide

theorem aux_origin (mode:Bool):aux mode 0=2:=by simp [aux,put,countCell]
theorem aux_flag (mode:Bool):aux mode 1=flag mode:=by simp [aux,put]

def control (mir mode:Bool) (F:Bits) (T h:Nat) (bs o:Bits):Bool:=
  decide (iterate (step .search (some (code mir mode)) F) (C mir T 0 h 0 0 (cell bs) (countCell 1) o) (2*bs.length+4)=C mir T 4 h 0 0 (countCell bs.length) (aux mode) o)
example:control false false [] 1 0 [] []=true:=by native_decide
example:control false true [true] 2 1 [true] [false]=true:=by native_decide
example:control false false [false,true] 5 2 [true,false,true,true] [true]=true:=by native_decide
example:control false true [false,true] 5 2 [true,false,true,true] [true]=true:=by native_decide
example:control true false [] 1 0 [] []=true:=by native_decide
example:control true true [true] 2 1 [true] [false]=true:=by native_decide
example:control true false [false,true] 5 2 [true,false,true,true] [true]=true:=by native_decide
example:control true true [false,true] 5 2 [true,false,true,true] [true]=true:=by native_decide
#print axioms legal
#print axioms run
#print axioms live
end ATG.PaperII.ModeCleanup1422
