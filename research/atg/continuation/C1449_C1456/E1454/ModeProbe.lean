import BodyOrientation
/-! Actual mode probe on the occupied auxiliary tape's cell1 after
orientation has been selected. Both work tapes and cursor are preserved. -/
namespace ATG.PaperII.ModeProbe1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned flipRow flip_cfg)
open ATG.PaperII.RowPadNative1333 (countCell count_lt)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.StatusStrip1308 (put_same)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option linter.unusedSimpArgs false

def row0 (s u v:Nat):Row:=if s=0 then ⟨1,[u,v,1,1,2,0]⟩ else ⟨if v=1 then 2 else 3,[u,v,1,1,0,0]⟩

def row (mir:Bool) (s u v:Nat):Row:=if mir then flipRow (row0 s v u) else row0 s u v

def code (mir:Bool):Code:=⟨2,(List.range 72).map (fun j=>row mir (j/36) (j%9/3) (j%3))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  cases mir <;> refine ⟨by decide,by decide,?_⟩
  · have h:(code false).rows.all (rowOK .search 2)=true:=by decide
    exact List.all_eq_true.mp h
  · have h:(code true).rows.all (rowOK .search 2)=true:=by decide
    exact List.all_eq_true.mp h

def C (mir mode:Bool) (T s h p w:Nat) (o:Bits):Config:=out (orient mir (cfg T s h 0 p (countCell w) (ModeCleanup1422.aux mode))) o

theorem rule_exact (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<2) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir) F (out (cfg T s h i j f g) o)=row mir s (f i) (g j):=by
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

theorem orient_step (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<2) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir)) F (out (orient mir (cfg T s h i j f g)) o)=
      applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow (row0 s (f i) (g j)) else row0 s (f i) (g j)):=by
  cases mir
  · simp only [orient,if_false,Bool.false_eq_true];rw [step];change (if s<2 then _ else _)=_;rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hi hj hs hf hg];rfl
  · simp only [orient,if_true,flip_cfg];rw [step];change (if s<2 then _ else _)=_;rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hj hi hs hg hf];rfl

theorem start (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 0 h 0 w o)=C mir mode T 1 h 1 w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (WidenHeaderLink1438.aux_lt _ _)]
  rw [show row0 0 (countCell w 0) (ModeCleanup1422.aux mode 0)=⟨1,[countCell w 0,ModeCleanup1422.aux mode 0,1,1,2,0]⟩ by rfl,
    SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem finish (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 1 h 1 w o)=C mir mode T (if mode then 3 else 2) h 0 w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hT (by decide) (count_lt _ _) (WidenHeaderLink1438.aux_lt _ _)]
  have hr:row0 1 (countCell w 0) (ModeCleanup1422.aux mode 1)=⟨if mode then 3 else 2,[countCell w 0,ModeCleanup1422.aux mode 1,1,1,0,0]⟩:=by rw [ModeCleanup1422.aux_flag];cases mode <;> rfl
  rw [hr,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) hT,put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem run (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir mode T 0 h 0 w o) 2=C mir mode T (if mode then 3 else 2) h 0 w o:=by
  rw [iterate,iterate,iterate,start mir mode F T h w o hh,finish mir mode F T h w o hT hh]

theorem state_of (mir mode:Bool) (T s h p w:Nat) (o:Bits):(C mir mode T s h p w o).state=s:=by cases mir <;> rfl

theorem live (mir mode:Bool) (F:Bits) (T h w j:Nat) (o:Bits) (hh:h≤F.length+1) (hj:j<2):
    (iterate (step .search (some (code mir)) F) (C mir mode T 0 h 0 w o) j).state<2:=by
  have he:j=0∨j=1:=by omega
  rcases he with rfl|rfl
  · rw [iterate,state_of];decide
  · rw [iterate,iterate,start mir mode F T h w o hh,state_of];decide

theorem ready_ext (mir mode:Bool) (T h w:Nat) (o:Bits):C mir mode T 0 h 0 w o=ExtendWidth1446.C mir mode T 0 h 0 w o:=rfl

theorem ready_orient (mir mode:Bool) (T h w:Nat) (o:Bits):C mir mode T 0 h 0 w o=BodyOrientation1454.C mir mode T 0 h 0 w o:=by cases mir <;> rfl

#print axioms run
#print axioms live
end ATG.PaperII.ModeProbe1454
