import CursorCycle
import OriginalHeader
/-! Materialize a unary width from the visible tail of the original raw
state count. Input begins on the first remaining true bit (if any) or
delimiter; consume through the false delimiter, rewind the empty marked
register and restore the original body cursor. -/
namespace ATG.PaperII.SuffixReader1389
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned grow flipCfg flipRow flip_cfg flip_apply marker_iff)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.StatusStrip1308 (put_same iterate_add)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def row0 (s a u v:Nat):Row:=if s=0 then ⟨1,[u,v,1,2,1,0]⟩ else OriginalHeader1357.row s a u v

def row (mir:Bool) (s a u v:Nat):Row:=if mir then flipRow (row0 s a v u) else row0 s a u v

def code (mir:Bool):Code:=⟨3,(List.range 108).map (fun j=>row mir (j/36) (j%36/9) (j%9/3) (j%3))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  cases mir <;> refine ⟨by decide,by decide,?_⟩
  · have h:(code false).rows.all (rowOK .search 3)=true:=by decide
    exact List.all_eq_true.mp h
  · have h:(code true).rows.all (rowOK .search 3)=true:=by decide
    exact List.all_eq_true.mp h

def C (mir:Bool) (T s h p k:Nat) (o:Bits):Config:=out (orient mir (cfg T s h p 0 (countCell k) (countCell 1))) o

theorem rule_exact (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<3) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir) F (out (cfg T s h i j f g) o)=row mir s (inputSymbol F h) (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (cfg T s h i j f g) o)=[f i,g j]:=by
    change scannedWork .search (cfg T s h i j f g)=[f i,g j]
    exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (cfg T s h i j f g) o).state (inputSymbol F (out (cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<108:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have ha:(inputSymbol F h*9+f i*3+g j)%36/9=inputSymbol F h:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,ha,hu,hv]

theorem orient_apply (mir:Bool) (F:Bits) (T s h i j d u v mh mi mj:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T):
    applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow ⟨d,[u,v,mh,mi,mj,0]⟩ else ⟨d,[u,v,mh,mi,mj,0]⟩)=
      out (orient mir (cfg T d (moveInput F.length h mh) (moveHead i mi) (moveHead j mj)
        (ATG.PaperII.StatusStrip1308.put f i u) (ATG.PaperII.StatusStrip1308.put g j v))) o:=by
  cases mir <;> simp [orient,flipRow,flipCfg,cfg,out,applyRow,tapes,List.range_succ,ATG.PaperII.StatusStrip1308.tab_set _ _ _ _ hi,ATG.PaperII.StatusStrip1308.tab_set _ _ _ _ hj,appendAction,List.getD_eq_getElem?_getD]

theorem orient_step (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<3) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir)) F (out (orient mir (cfg T s h i j f g)) o)=
      applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow (row0 s (inputSymbol F h) (f i) (g j)) else row0 s (inputSymbol F h) (f i) (g j)):=by
  cases mir
  · simp only [orient,if_false,Bool.false_eq_true]
    rw [step]
    change (if s<3 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hi hj hs hf hg];rfl
  · simp only [orient,if_true,flip_cfg]
    rw [step]
    change (if s<3 then _ else _)=_
    rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hj hi hs hg hf];rfl

def F (P D:Bits) (m:Nat):Bits:=P++(List.replicate m true++[false])++D

theorem bit_true (P D:Bits) (m k:Nat) (hk:k<m):inputSymbol (F P D m) (P.length+k+1)=2:=by
  have h:=RowPadNative1333.input_bit P (List.replicate m true) ([false]++D) k (by simp;omega)
  simpa [F,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_replicate,hk,trit,bitNat] using h

theorem bit_false (P D:Bits) (m:Nat):inputSymbol (F P D m) (P.length+m+1)=1:=by
  have h:=RowPadNative1333.input_bit (P++List.replicate m true) [false] D 0 (by decide)
  simpa [F,List.append_assoc,trit,bitNat] using h

theorem start (mir:Bool) (P D:Bits) (m T:Nat) (o:Bits):
    step .search (some (code mir)) (F P D m) (C mir T 0 (P.length+1) 0 0 o)=C mir T 1 (P.length+1) 1 0 o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row0 0 (inputSymbol (F P D m) (P.length+1)) (countCell 0 0) (countCell 1 0)=⟨1,[countCell 0 0,countCell 1 0,1,2,1,0]⟩ by rfl,
    orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  have hh:P.length+1≤(F P D m).length+1:=by simp [F] <;> omega
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem load_step (mir:Bool) (P D:Bits) (m k T:Nat) (o:Bits) (hk:k<m) (hT:m+1≤T):
    step .search (some (code mir)) (F P D m) (C mir T 1 (P.length+k+1) (k+1) k o)=C mir T 1 (P.length+k+2) (k+2) (k+1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _),bit_true P D m k hk]
  rw [show row0 1 2 (countCell k (k+1)) (countCell 1 0)=⟨1,[1,countCell 1 0,2,2,1,0]⟩ by rfl,
    orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _),grow,put_same]
  have hh:P.length+k+2≤(F P D m).length+1:=by simp [F] <;> omega
  simp [moveInput,moveHead,Nat.min_eq_right hh,show P.length+k+1+2-1=P.length+k+2 by omega]

theorem load_all (mir:Bool) (P D:Bits) (m k T:Nat) (o:Bits) (hk:k≤m) (hT:m+1≤T):
    iterate (step .search (some (code mir)) (F P D m)) (C mir T 1 (P.length+1) 1 0 o) k=C mir T 1 (P.length+k+1) (k+1) k o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),load_step mir P D m k T o (by omega) hT];rfl

theorem delimiter (mir:Bool) (P D:Bits) (m T:Nat) (o:Bits) (hT:m+1≤T):
    step .search (some (code mir)) (F P D m) (C mir T 1 (P.length+m+1) (m+1) m o)=C mir T 2 (P.length+m+2) m (m+1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _),bit_false P D m]
  rw [show row0 1 1 (countCell m (m+1)) (countCell 1 0)=⟨2,[1,countCell 1 0,2,0,1,0]⟩ by rfl,
    orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _),grow,put_same]
  have hh:P.length+m+2≤(F P D m).length+1:=by simp [F] <;> omega
  simp [moveInput,moveHead,Nat.min_eq_right hh,show P.length+m+1+2-1=P.length+m+2 by omega]

theorem rewind_step (mir:Bool) (P D:Bits) (m i T:Nat) (o:Bits) (hi:0<i) (hm:i≤m) (hT:m+1≤T):
    step .search (some (code mir)) (F P D m) (C mir T 2 (P.length+m+2) i (m+1) o)=C mir T 2 (P.length+m+2) (i-1) (m+1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  have hu:countCell (m+1) i≠2:=by rw [ne_eq,marker_iff];omega
  rw [show row0 2 (inputSymbol (F P D m) (P.length+m+2)) (countCell (m+1) i) (countCell 1 0)=
    ⟨2,[countCell (m+1) i,countCell 1 0,1,0,1,0]⟩ by simp [row0,OriginalHeader1357.row,hu],
    orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _),put_same,put_same]
  have hh:P.length+m+2≤(F P D m).length+1:=by simp [F] <;> omega
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem rewind_all (mir:Bool) (P D:Bits) (m i k T:Nat) (o:Bits) (hi:i≤m) (hk:k≤i) (hT:m+1≤T):
    iterate (step .search (some (code mir)) (F P D m)) (C mir T 2 (P.length+m+2) i (m+1) o) k=C mir T 2 (P.length+m+2) (i-k) (m+1) o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),rewind_step mir P D m (i-k) T o (by omega) (by omega) hT];congr 1

theorem finish (mir:Bool) (P D:Bits) (m T:Nat) (o:Bits):
    step .search (some (code mir)) (F P D m) (C mir T 2 (P.length+m+2) 0 (m+1) o)=C mir T 3 (P.length+m+2) 0 (m+1) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row0 2 (inputSymbol (F P D m) (P.length+m+2)) (countCell (m+1) 0) (countCell 1 0)=
    ⟨3,[countCell (m+1) 0,countCell 1 0,1,1,1,0]⟩ by rfl,
    orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  have hh:P.length+m+2≤(F P D m).length+1:=by simp [F] <;> omega
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem run (mir:Bool) (P D:Bits) (m T:Nat) (o:Bits) (hT:m+1≤T):
    iterate (step .search (some (code mir)) (F P D m)) (C mir T 0 (P.length+1) 0 0 o) (2*m+3)=C mir T 3 (P.length+m+2) 0 (m+1) o:=by
  let G:=step .search (some (code mir)) (F P D m)
  have h0:iterate G (C mir T 0 (P.length+1) 0 0 o) 1=C mir T 1 (P.length+1) 1 0 o:=start mir P D m T o
  have h1:=load_all mir P D m m T o (Nat.le_refl _) hT
  have h2:iterate G (C mir T 1 (P.length+m+1) (m+1) m o) 1=C mir T 2 (P.length+m+2) m (m+1) o:=delimiter mir P D m T o hT
  have h3:iterate G (C mir T 2 (P.length+m+2) m (m+1) o) m=C mir T 2 (P.length+m+2) 0 (m+1) o:=by simpa using rewind_all mir P D m m m T o (Nat.le_refl _) (Nat.le_refl _) hT
  have h4:iterate G (C mir T 2 (P.length+m+2) 0 (m+1) o) 1=C mir T 3 (P.length+m+2) 0 (m+1) o:=finish mir P D m T o
  change iterate G _ (2*m+3)=_
  rw [show 2*m+3=(((1+m)+1)+m)+1 by omega,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4]

theorem width_le (q:Nat):width q≤q+1:=by
  by_cases hq:q=1
  · subst q;decide
  unfold width
  rw [Nat.log2_def]
  split
  next h=>have h1:=Nat.log2_le_self ((q+1)/2);omega
  next h=>omega

theorem width_pos (q:Nat):0<width q:=by unfold width;omega

/-- The source tail of the actual raw descriptor is exactly a unary
ruler of width q when started at the staged cursor. -/
theorem raw_run (mir:Bool) (D:Bits) (q T:Nat) (o:Bits) (hT:width q≤T):
    iterate (step .search (some (code mir)) (WidthRegister1341.widthHeader q++D))
      (C mir T 0 (q+2-width q) 0 0 o) (2*(width q-1)+3)=C mir T 3 (q+2) 0 (width q) o:=by
  let m:=width q-1
  let P:=List.replicate (q+1-width q) true
  have hw:=width_le q
  have hp:=width_pos q
  have hlen:P.length=q+1-width q:=by simp [P]
  have h0:P.length+1=q+2-width q:=by omega
  have h1:P.length+m+2=q+2:=by dsimp [m];omega
  have h2:m+1=width q:=by dsimp [m];omega
  have h3:F P D m=WidthRegister1341.widthHeader q++D:=by
    have hsum:q+1-width q+m=q:=by dsimp [m];omega
    change List.replicate (q+1-width q) true++(List.replicate m true++[false])++D=(List.replicate q true++[false])++D
    rw [←List.append_assoc (List.replicate (q+1-width q) true) (List.replicate m true) [false],List.replicate_append_replicate,hsum]
  have hRun:=run mir P D m T o (by omega)
  rw [h0,h1,h2,h3] at hRun
  exact hRun

theorem ready_from_cursor (mir:Bool) (q T:Nat) (o:Bits) (ho:o.length=width q):
    C (!mir) T 0 (q+2-width q) 0 0 o=
      {ATG.PaperII.CursorCycle1389.staged (out (ATG.PaperII.CyclicHalve1374.stop mir T (q+2) 1) o) with state:=0}:=by
  cases mir <;> simp [C,orient,cfg,out,flipCfg,ATG.PaperII.CyclicHalve1374.stop,ATG.PaperII.ThresholdNative1365.C,ATG.PaperII.CursorCycle1389.staged,ho]

def control (mir:Bool) (D:Bits) (q T:Nat):Bool:=
  decide (iterate (step .search (some (code mir)) (WidthRegister1341.widthHeader q++D))
    (C mir T 0 (q+2-width q) 0 0 (List.replicate (width q) true)) (2*(width q-1)+3)=
    C mir T 3 (q+2) 0 (width q) (List.replicate (width q) true))
example:control false [] 0 2=true:=by native_decide
example:control false [true,false] 1 3=true:=by native_decide
example:control false [false,true] 7 9=true:=by native_decide
example:control false [true] 31 33=true:=by native_decide
example:control true [] 0 2=true:=by native_decide
example:control true [true,false] 1 3=true:=by native_decide
example:control true [false,true] 7 9=true:=by native_decide
example:control true [true] 31 33=true:=by native_decide
#print axioms raw_run
#print axioms ready_from_cursor
#print axioms legal
#print axioms orient_apply
#print axioms run
end ATG.PaperII.SuffixReader1389
