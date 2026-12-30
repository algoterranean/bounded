import HeaderLive
/-! Actual row-width extension. Append exactly twelve unary cells to
old destination-width register (six two-bit search actions) and rewind
to first count cell, preserving physical aux mode, cursor and output. -/
namespace ATG.PaperII.ExtendWidth1446
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.UnaryHalve1349 (cfg scanned grow flipRow flip_cfg marker_iff)
open ATG.PaperII.RowPadNative1333 (countCell count_lt count_mark count_end)
open ATG.PaperII.ThresholdNative1365 (orient)
open ATG.PaperII.CountedCycle1381 (out)
open ATG.PaperII.StatusStrip1308 (put put_same iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def row0 (s u v:Nat):Row:=
  if s=0 then ⟨1,[u,v,1,2,1,0]⟩
  else if s=1 then (if u=1 then ⟨1,[u,v,1,2,1,0]⟩ else ⟨2,[u,v,1,1,1,0]⟩)
  else if s<13 then ⟨s+1,[1,v,1,2,1,0]⟩
  else if s=13 then ⟨14,[1,v,1,0,1,0]⟩
  else if u=2 then ⟨15,[u,v,1,2,1,0]⟩ else ⟨14,[u,v,1,0,1,0]⟩

def row (mir:Bool) (s u v:Nat):Row:=if mir then flipRow (row0 s v u) else row0 s u v

def code (mir:Bool):Code:=⟨15,(List.range 540).map (fun j=>row mir (j/36) (j%9/3) (j%3))⟩

theorem legal (mir:Bool):Legal .search (code mir):=by
  refine ⟨by change 0<15;decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<540:=List.mem_range.mp hj
  have hs:j/36<15:=by omega
  have hu:j%9/3<3:=by omega
  have hv:j%3<3:=by omega
  have hOK:∀ s<15,∀ u<3,∀ v<3,rowOK .search 15 (row mir s u v)=true:=by
    intro s hs u hu v hv
    have he:s=0∨s=1∨s=2∨s=3∨s=4∨s=5∨s=6∨s=7∨s=8∨s=9∨s=10∨s=11∨s=12∨s=13∨s=14:=by omega
    have hU:u=0∨u=1∨u=2:=by omega
    have hV:v=0∨v=1∨v=2:=by omega
    cases mir <;> rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hU with rfl|rfl|rfl <;> rcases hV with rfl|rfl|rfl <;> decide
  exact hOK _ hs _ hu _ hv

def C (mir mode:Bool) (T s h p w:Nat) (o:Bits):Config:=out (orient mir (cfg T s h p 0 (countCell w) (ModeCleanup1422.aux mode))) o

theorem rule_exact (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<15) (hf:f i<3) (hg:g j<3):
    actualRule .search (code mir) F (out (cfg T s h i j f g) o)=row mir s (f i) (g j):=by
  unfold actualRule
  have he:scannedWork .search (out (cfg T s h i j f g) o)=[f i,g j]:=by change scannedWork .search (cfg T s h i j f g)=[f i,g j];exact scanned T s h i j f g hi hj
  rw [he]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (out (cfg T s h i j f g) o).state (inputSymbol F (out (cfg T s h i j f g) o).inputHead) [f i,g j]=s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,out,rowIndex,search_scans,scanCode];omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<540:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem orient_step (mir:Bool) (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (o:Bits)
    (hi:i≤T) (hj:j≤T) (hs:s<15) (hf:f i<3) (hg:g j<3):
    step .search (some (code mir)) F (out (orient mir (cfg T s h i j f g)) o)=
      applyRow .search F (out (orient mir (cfg T s h i j f g)) o) (if mir then flipRow (row0 s (f i) (g j)) else row0 s (f i) (g j)):=by
  cases mir
  · simp only [orient,if_false,Bool.false_eq_true];rw [step];change (if s<15 then _ else _)=_;rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hi hj hs hf hg];rfl
  · simp only [orient,if_true,flip_cfg];rw [step];change (if s<15 then _ else _)=_;rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ _ _ hj hi hs hg hf];rfl

theorem aux_lt (mode:Bool) (j:Nat):ModeCleanup1422.aux mode j<3:=WidenHeaderLink1438.aux_lt mode j

theorem start (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 0 h 0 w o)=C mir mode T 1 h 1 w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (aux_lt _ _)]
  rw [show row0 0 (countCell w 0) (ModeCleanup1422.aux mode 0)=⟨1,[countCell w 0,ModeCleanup1422.aux mode 0,1,2,1,0]⟩ by rfl,
    SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem scan_step (mir mode:Bool) (F:Bits) (T h w k:Nat) (o:Bits) (hk:k<w) (hT:w+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 1 h (k+1) w o)=C mir mode T 1 h (k+2) w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _) (by decide) (count_lt _ _) (aux_lt _ _)]
  have hu:countCell w (k+1)=1:=count_mark w (k+1) (by omega) (by omega)
  rw [show row0 1 (countCell w (k+1)) (ModeCleanup1422.aux mode 0)=⟨1,[countCell w (k+1),ModeCleanup1422.aux mode 0,1,2,1,0]⟩ by simp [row0,hu],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem scan_all (mir mode:Bool) (F:Bits) (T h w k:Nat) (o:Bits) (hk:k≤w) (hT:w+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir mode T 1 h 1 w o) k=C mir mode T 1 h (k+1) w o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),scan_step mir mode F T h w k o (by omega) hT hh]

theorem blank_entry (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:w+1≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 1 h (w+1) w o)=C mir mode T 2 h (w+1) w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (aux_lt _ _)]
  rw [show row0 1 (countCell w (w+1)) (ModeCleanup1422.aux mode 0)=⟨2,[countCell w (w+1),ModeCleanup1422.aux mode 0,1,1,1,0]⟩ by simp [row0,count_end],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem append_step (mir mode:Bool) (F:Bits) (T h w k:Nat) (o:Bits) (hk:k<11) (hT:w+12≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T (2+k) h (w+k+1) (w+k) o)=C mir mode T (2+k+1) h (w+k+2) (w+k+1) o:=by
  unfold C
  have hp:w+k+1≤T:=by omega
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hp (Nat.zero_le _) (by omega) (count_lt _ _) (aux_lt _ _)]
  rw [show row0 (2+k) (countCell (w+k) (w+k+1)) (ModeCleanup1422.aux mode 0)=⟨2+k+1,[1,ModeCleanup1422.aux mode 0,1,2,1,0]⟩ by simp [row0,show 2+k≠0 by omega,show 2+k≠1 by omega,show 2+k<13 by omega],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (Nat.zero_le _),grow,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem append_all (mir mode:Bool) (F:Bits) (T h w k:Nat) (o:Bits) (hk:k≤11) (hT:w+12≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir mode T 2 h (w+1) w o) k=C mir mode T (2+k) h (w+k+1) (w+k) o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),append_step mir mode F T h w k o (by omega) hT hh];rfl

theorem final_append (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:w+12≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 13 h (w+12) (w+11) o)=C mir mode T 14 h (w+11) (w+12) o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (aux_lt _ _)]
  rw [show row0 13 (countCell (w+11) (w+12)) (ModeCleanup1422.aux mode 0)=⟨14,[1,ModeCleanup1422.aux mode 0,1,0,1,0]⟩ by rfl,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _),show w+11+1=w+12 by omega]
  rw [show put (countCell (w+11)) (w+12) 1=countCell (w+12) from grow (w+11),put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem rewind_step (mir mode:Bool) (F:Bits) (T h w p:Nat) (o:Bits) (hp:0<p) (hT:p≤T) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 14 h p w o)=C mir mode T 14 h (p-1) w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (aux_lt _ _)]
  have hu:countCell w p≠2:=by rw [ne_eq,marker_iff];omega
  rw [show row0 14 (countCell w p) (ModeCleanup1422.aux mode 0)=⟨14,[countCell w p,ModeCleanup1422.aux mode 0,1,0,1,0]⟩ by simp [row0,hu],SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem rewind_all (mir mode:Bool) (F:Bits) (T h w p k:Nat) (o:Bits) (hk:k≤p) (hT:p≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir mode T 14 h p w o) k=C mir mode T 14 h (p-k) w o:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),rewind_step mir mode F T h w (p-k) o (by omega) (by omega) hh];congr 1

theorem finish (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hh:h≤F.length+1):
    step .search (some (code mir)) F (C mir mode T 14 h 0 w o)=C mir mode T 15 h 1 w o:=by
  unfold C
  rw [orient_step _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (aux_lt _ _)]
  rw [show row0 14 (countCell w 0) (ModeCleanup1422.aux mode 0)=⟨15,[countCell w 0,ModeCleanup1422.aux mode 0,1,2,1,0]⟩ by rfl,SuffixReader1389.orient_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  simp [moveInput,moveHead,Nat.min_eq_right hh]

theorem run (mir mode:Bool) (F:Bits) (T h w:Nat) (o:Bits) (hT:w+12≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir mode T 0 h 0 w o) (2*w+26)=C mir mode T 15 h 1 (w+12) o:=by
  let G:=step .search (some (code mir)) F
  have h0:iterate G (C mir mode T 0 h 0 w o) 1=C mir mode T 1 h 1 w o:=start mir mode F T h w o hh
  have h1:=scan_all mir mode F T h w w o (Nat.le_refl _) (by omega) hh
  have h2:iterate G (C mir mode T 1 h (w+1) w o) 1=C mir mode T 2 h (w+1) w o:=blank_entry mir mode F T h w o (by omega) hh
  have h3:=append_all mir mode F T h w 11 o (by decide) hT hh
  have h4:iterate G (C mir mode T 13 h (w+12) (w+11) o) 1=C mir mode T 14 h (w+11) (w+12) o:=final_append mir mode F T h w o hT hh
  have h5:iterate G (C mir mode T 14 h (w+11) (w+12) o) (w+11)=C mir mode T 14 h 0 (w+12) o:=by simpa using rewind_all mir mode F T h (w+12) (w+11) (w+11) o (Nat.le_refl _) (by omega) hh
  have h6:iterate G (C mir mode T 14 h 0 (w+12) o) 1=C mir mode T 15 h 1 (w+12) o:=finish mir mode F T h (w+12) o hh
  change iterate G _ (2*w+26)=_
  rw [show 2*w+26=((((((1+w)+1)+11)+1)+(w+11))+1) by omega,iterate_add G _ (((((1+w)+1)+11)+1)+(w+11)) 1,iterate_add G _ ((((1+w)+1)+11)+1) (w+11),iterate_add G _ (((1+w)+1)+11) 1,iterate_add G _ ((1+w)+1) 11,iterate_add G _ (1+w) 1,iterate_add G _ 1 w,h0,h1,h2,h3,h4,h5,h6]

theorem run_native (mir mode:Bool) (F:Bits) (T h q:Nat) (o:Bits) (hT:rowWidth .search q≤T) (hh:h≤F.length+1):
    iterate (step .search (some (code mir)) F) (C mir mode T 0 h 0 (width q) o) (2*width q+26)=C mir mode T 15 h 1 (rowWidth .search q) o:=by
  exact run mir mode F T h (width q) o hT hh

theorem state_of (mir mode:Bool) (T s h p w:Nat) (o:Bits):(C mir mode T s h p w o).state=s:=by cases mir <;> rfl

theorem live (mir mode:Bool) (F:Bits) (T h w j:Nat) (o:Bits) (hT:w+12≤T) (hh:h≤F.length+1) (hj:j<2*w+26):
    (iterate (step .search (some (code mir)) F) (C mir mode T 0 h 0 w o) j).state<15:=by
  let G:=step .search (some (code mir)) F
  have h0:iterate G (C mir mode T 0 h 0 w o) 1=C mir mode T 1 h 1 w o:=start mir mode F T h w o hh
  have h1:=scan_all mir mode F T h w w o (Nat.le_refl _) (by omega) hh
  have h2:iterate G (C mir mode T 1 h (w+1) w o) 1=C mir mode T 2 h (w+1) w o:=blank_entry mir mode F T h w o (by omega) hh
  have h3:=append_all mir mode F T h w 11 o (by decide) hT hh
  have h4:iterate G (C mir mode T 13 h (w+12) (w+11) o) 1=C mir mode T 14 h (w+11) (w+12) o:=final_append mir mode F T h w o hT hh
  change (iterate G (C mir mode T 0 h 0 w o) j).state<15
  by_cases hz:j=0
  · subst j;rw [iterate,state_of];decide
  · by_cases hs:j≤w+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,scan_all mir mode F T h w (j-1) o (by omega) (by omega) hh,state_of];decide
    · by_cases hp:j≤w+13
      · let k:=j-(1+w+1)
        have hk:k≤11:=by dsimp [k];omega
        rw [show j=((1+w)+1)+k by dsimp [k];omega,iterate_add,iterate_add,iterate_add,h0,h1,h2,append_all mir mode F T h w k o hk hT hh,state_of];omega
      · let k:=j-(w+14)
        have hk:k≤w+11:=by dsimp [k];omega
        rw [show j=((((1+w)+1)+11)+1)+k by dsimp [k];omega,iterate_add G _ ((((1+w)+1)+11)+1) k,iterate_add G _ (((1+w)+1)+11) 1,iterate_add G _ ((1+w)+1) 11,iterate_add G _ (1+w) 1,iterate_add G _ 1 w,h0,h1,h2,h3,h4,rewind_all mir mode F T h (w+12) (w+11) k o hk (by omega) hh,state_of];decide

#print axioms live
#print axioms legal
#print axioms run
#print axioms run_native
end ATG.PaperII.ExtendWidth1446
