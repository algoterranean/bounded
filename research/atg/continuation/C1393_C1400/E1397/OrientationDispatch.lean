import CursorLive
/-! Actual two-tick orientation discriminator. It probes physical tape 0
cell 1 (one vs blank) and restores the true origin. YES means tape0
contains one unary cell, so the width reader must use tape1. -/
namespace ATG.PaperII.OrientationDispatch1397
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.StatusStrip1308 (put_same)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option linter.unusedSimpArgs false

def row (s u v:Nat):Row:=if s=0 then ⟨1,[u,v,1,2,1,0]⟩ else ⟨if u=1 then 2 else 3,[u,v,1,0,1,0]⟩

def code:Code:=⟨2,(List.range 72).map (fun j=>row (j/36) (j%9/3) (j%3))⟩

theorem legal:Legal .search code:=by
  refine ⟨by decide,by decide,?_⟩
  have h:code.rows.all (rowOK .search 2)=true:=by decide
  exact List.all_eq_true.mp h

def C (mir:Bool) (T s h p:Nat) (o:Bits):Config:=out (cfg T s h p 0 (countCell (if mir then 0 else 1)) (countCell (if mir then 1 else 0))) o

theorem rule_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<2) (hf:f i<3) (hg:g j<3):
    actualRule .search code F (out (cfg T s h i j f g) o)=row s (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (cfg T s h i j f g) o)=[f i,g j]:=by change scannedWork .search (cfg T s h i j f g)=[f i,g j];exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (cfg T s h i j f g) o).state (inputSymbol F (out (cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<72:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem step_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<2) (hf:f i<3) (hg:g j<3):
    step .search (some code) F (out (cfg T s h i j f g) o)=applyRow .search F (out (cfg T s h i j f g) o) (row s (f i) (g j)):=by
  rw [step]
  change (if s<2 then _ else _)=_
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ hi hj hs hf hg]

theorem start (mir:Bool) (F:Bits) (T h:Nat) (o:Bits) (hh:h≤F.length+1):
    step .search (some code) F (C mir T 0 h 0 o)=C mir T 1 h 1 o:=by
  unfold C
  rw [step_exact _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 0 (countCell (if mir then 0 else 1) 0) (countCell (if mir then 1 else 0) 0)=⟨1,[countCell (if mir then 0 else 1) 0,countCell (if mir then 1 else 0) 0,1,2,1,0]⟩ by rfl]
  simpa [ATG.PaperII.ThresholdNative1365.orient,put_same,moveInput,moveHead,Nat.min_eq_right hh] using SuffixReader1389.orient_apply false F T 0 h 0 0 1 (countCell (if mir then 0 else 1) 0) (countCell (if mir then 1 else 0) 0) 1 2 1 (countCell (if mir then 0 else 1)) (countCell (if mir then 1 else 0)) o (Nat.zero_le _) (Nat.zero_le _)

theorem finish (mir:Bool) (F:Bits) (T h:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1):
    step .search (some code) F (C mir T 1 h 1 o)=C mir T (if mir then 3 else 2) h 0 o:=by
  unfold C
  rw [step_exact _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 1 (countCell (if mir then 0 else 1) 1) (countCell (if mir then 1 else 0) 0)=⟨if mir then 3 else 2,[countCell (if mir then 0 else 1) 1,countCell (if mir then 1 else 0) 0,1,0,1,0]⟩ by cases mir <;> rfl]
  simpa [ATG.PaperII.ThresholdNative1365.orient,put_same,moveInput,moveHead,Nat.min_eq_right hh] using SuffixReader1389.orient_apply false F T 1 h 1 0 (if mir then 3 else 2) (countCell (if mir then 0 else 1) 1) (countCell (if mir then 1 else 0) 0) 1 0 1 (countCell (if mir then 0 else 1)) (countCell (if mir then 1 else 0)) o hT (Nat.zero_le _)

theorem run (mir:Bool) (F:Bits) (T h:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (C mir T 0 h 0 o) 2=C mir T (if mir then 3 else 2) h 0 o:=by
  rw [iterate,iterate,iterate,start mir F T h o hh,finish mir F T h o hT hh]

theorem live (mir:Bool) (F:Bits) (T h j:Nat) (o:Bits) (hh:h≤F.length+1) (hj:j<2):
    (iterate (step .search (some code) F) (C mir T 0 h 0 o) j).state<2:=by
  have he:j=0∨j=1:=by omega
  rcases he with rfl|rfl
  · rw [iterate];change 0<2;decide
  · rw [iterate,iterate,start mir F T h o hh];change 1<2;decide

theorem reader_ready (mir:Bool) (T h:Nat) (o:Bits):C mir T 0 h 0 o=SuffixReader1389.C (!mir) T 0 h 0 0 o:=by cases mir <;> rfl

theorem cursor_ready (mir:Bool) (q T:Nat) (o:Bits) (ho:o.length=width q):
    C mir T 0 (q+2-width q) 0 o={CursorCycle1389.staged (out (CyclicHalve1374.stop mir T (q+2) 1) o) with state:=0}:=by
  rw [reader_ready, SuffixReader1389.ready_from_cursor mir q T o ho]

#print axioms run
#print axioms live
#print axioms cursor_ready
end ATG.PaperII.OrientationDispatch1397
