import RowPadNative
/-! Real destructive unary-halving native search pass. Starting with
two physical origin markers, consume exactly n source unary ones and
write one destination unary one per pair. Clear original source
suffix, rewind both heads and preserve external input head. The
result can be used by alternating two tape roles in a log2 driver. -/
namespace ATG.PaperII.UnaryHalve1349
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.StatusStrip1308 (tab tab_get tab_set put put_same blank iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell count_lt count_mark count_end)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def sourceCell (n k j:Nat):Nat:=if j=0 then 2 else if k<j ∧ j≤n then 1 else 0

def cfg (T s h i j:Nat) (f g:Nat→Nat):Config:=
  ⟨s,h,[i,j],[tab T f,tab T g],[]⟩

def row (s u v:Nat):Row:=
  if s=0 then ⟨1,[u,v,1,2,2,0]⟩
  else if s=1 then
    if u=1 then ⟨2,[0,v,1,2,1,0]⟩
    else ⟨3,[u,v,1,1,1,0]⟩
  else if s=2 then
    if u=1 then ⟨1,[0,1,1,2,2,0]⟩
    else ⟨3,[u,v,1,1,1,0]⟩
  else if u=2 ∧ v=2 then ⟨4,[u,v,1,1,1,0]⟩
  else ⟨3,[u,v,1,if u=2 then 1 else 0,if v=2 then 1 else 0,0]⟩

def code:Code:=⟨4,(List.range (4*36)).map (fun j=>row (j/36) (j%9/3) (j%3))⟩

theorem code_legal:Legal .search code:=by
  refine ⟨by decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<144:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2∨j/36=3:=by omega
  have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  have hv:j%3=0∨j%3=1∨j%3=2:=by omega
  rcases hs with hs|hs|hs|hs <;> rcases hu with hu|hu|hu <;>
    rcases hv with hv|hv|hv <;> rw [hs,hu,hv] <;> decide

theorem source_lt (n k j:Nat):sourceCell n k j<3:=by
  by_cases h:j=0
  · simp [sourceCell,h]
  · simp [sourceCell,h];split <;> omega

theorem source_initial (n:Nat):sourceCell n 0=countCell n:=by
  funext j
  by_cases h:j=0
  · simp [sourceCell,countCell,h]
  · simp [sourceCell,countCell,h,show 0<j by omega]

theorem source_empty (n:Nat):sourceCell n n=countCell 0:=by
  funext j
  by_cases h:j=0
  · simp [sourceCell,countCell,h]
  · have hn:¬(n<j ∧ j≤n):=by omega
    simp [sourceCell,countCell,h,hn]

theorem source_here (n k:Nat) (hk:k<n):sourceCell n k (k+1)=1:=by
  simp [sourceCell,show k+1≤n by omega]

theorem erase_next (n k:Nat):put (sourceCell n k) (k+1) 0=sourceCell n (k+1):=by
  funext j
  by_cases he:j=k+1
  · subst j;simp [put,sourceCell]
  · by_cases h:j=0
    · subst j;simp [put,sourceCell]
    · have hh:(k<j ∧ j≤n)↔(k+1<j ∧ j≤n):=by omega
      simp [put,sourceCell,he,h,hh]

theorem grow (m:Nat):put (countCell m) (m+1) 1=countCell (m+1):=by
  funext j
  by_cases he:j=m+1
  · subst j;simp [put,countCell]
  · by_cases h:j=0
    · subst j;simp [put,countCell]
    · by_cases hj:j≤m
      · simp [put,countCell,he,h,hj,show j≤m+1 by omega]
      · simp [put,countCell,he,h,hj,show ¬j≤m+1 by omega]

theorem scanned (T s h i j:Nat) (f g:Nat→Nat) (hi:i≤T) (hj:j≤T):
    scannedWork .search (cfg T s h i j f g)=[f i,g j]:=by
  have hf:=tab_get T f i hi
  have hg:=tab_get T g j hj
  simp only [List.getD_eq_getElem?_getD] at hf hg
  simp [cfg,scannedWork,tapes,List.range_succ,hf,hg]

theorem actual_rule (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    actualRule .search code F (cfg T s h i j f g)=row s (f i) (g j):=by
  unfold actualRule
  rw [scanned _ _ _ _ _ _ _ hi hj]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (cfg T s h i j f g).state
      (inputSymbol F (cfg T s h i j f g).inputHead) [f i,g j]=
      s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,rowIndex,search_scans,scanCode]
    omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<4*36:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem apply_exact (F:Bits) (T s h i j d u v mi mj:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hh:h≤F.length+1):
    applyRow .search F (cfg T s h i j f g) ⟨d,[u,v,1,mi,mj,0]⟩=
      cfg T d h (moveHead i mi) (moveHead j mj) (put f i u) (put g j v):=by
  simp [applyRow,cfg,tapes,List.range_succ,moveHead,moveInput,appendAction,
    tab_set _ _ _ _ hi,tab_set _ _ _ _ hj,Nat.min_eq_right hh]

theorem step_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    step .search (some code) F (cfg T s h i j f g)=
      applyRow .search F (cfg T s h i j f g) (row s (f i) (g j)):=by
  rw [step]
  change (if s<4 then _ else _) = _
  rw [if_pos hs,actual_rule _ _ _ _ _ _ _ _ hi hj hs hf hg]

def phase (k:Nat):Nat:=if k%2=0 then 1 else 2

def processCfg (T n h k:Nat):Config:=
  cfg T (phase k) h (k+1) (k/2+1) (sourceCell n k) (countCell (k/2))

theorem start (F:Bits) (T n h:Nat) (hh:h≤F.length+1):
    step .search (some code) F (cfg T 0 h 0 0 (countCell n) (countCell 0))=
      processCfg T n h 0:=by
  rw [step_exact _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 0 (countCell n 0) (countCell 0 0)=
    ⟨1,[countCell n 0,countCell 0 0,1,2,2,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) hh,
    put_same,put_same]
  rw [←source_initial n]
  rfl

theorem process_step (F:Bits) (T n h k:Nat)
    (hk:k<n) (hT:n+1≤T) (hh:h≤F.length+1):
    step .search (some code) F (processCfg T n h k)=processCfg T n h (k+1):=by
  unfold processCfg
  have hi:k+1≤T:=by omega
  have hj:k/2+1≤T:=by omega
  have hs:phase k<4:=by unfold phase;split <;> omega
  rw [step_exact _ _ _ _ _ _ _ _ hi hj hs (source_lt _ _ _) (count_lt _ _)]
  by_cases he:k%2=0
  · have hrow:row (phase k) (sourceCell n k (k+1)) (countCell (k/2) (k/2+1))=
        ⟨2,[0,countCell (k/2) (k/2+1),1,2,1,0]⟩:=by simp [row,phase,he,source_here _ _ hk]
    rw [hrow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj hh,erase_next,put_same]
    have hphase:phase (k+1)=2:=by unfold phase;rw [if_neg (by omega)]
    have hhalf:(k+1)/2=k/2:=by omega
    rw [hphase,hhalf]
    simp [moveHead]
  · have hrow:row (phase k) (sourceCell n k (k+1)) (countCell (k/2) (k/2+1))=
        ⟨1,[0,1,1,2,2,0]⟩:=by simp [row,phase,he,source_here _ _ hk]
    rw [hrow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj hh,erase_next,grow]
    have hphase:phase (k+1)=1:=by unfold phase;rw [if_pos (by omega)]
    have hhalf:(k+1)/2=k/2+1:=by omega
    rw [hphase,hhalf]
    simp [moveHead]

theorem process_all (F:Bits) (T n h k:Nat) (hk:k≤n) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (processCfg T n h 0) k=processCfg T n h k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),process_step F T n h k (by omega) hT hh]

theorem end_process (F:Bits) (T n h:Nat) (hT:n+1≤T) (hh:h≤F.length+1):
    step .search (some code) F (processCfg T n h n)=
      cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2)):=by
  unfold processCfg
  have hj:n/2+1≤T:=by omega
  have hs:phase n<4:=by unfold phase;split <;> omega
  rw [step_exact _ _ _ _ _ _ _ _ hT hj hs (source_lt _ _ _) (count_lt _ _)]
  have hrow:row (phase n) (sourceCell n n (n+1)) (countCell (n/2) (n/2+1))=
    ⟨3,[sourceCell n n (n+1),countCell (n/2) (n/2+1),1,1,1,0]⟩:=by
    rw [source_empty]
    have hz:countCell 0 (n+1)=0:=by simp [countCell]
    by_cases he:n%2=0 <;> simp [phase,he,row,hz]
  rw [hrow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hT hj hh,put_same,put_same,source_empty]
  simp [moveHead]

theorem marker_iff (w i:Nat):countCell w i=2 ↔ i=0:=by
  by_cases h:i=0
  · simp [h,countCell]
  · simp [countCell,h];split <;> decide

theorem rewind_step (F:Bits) (T m h i j:Nat) (hi:i≤T) (hj:j≤T) (hip:0<i)
    (hh:h≤F.length+1):
    step .search (some code) F (cfg T 3 h i j (countCell 0) (countCell m))=
      cfg T 3 h (i-1) (j-1) (countCell 0) (countCell m):=by
  rw [step_exact _ _ _ _ _ _ _ _ hi hj (by decide) (count_lt _ _) (count_lt _ _)]
  have hu:countCell 0 i≠2:=by rw [ne_eq,marker_iff];omega
  by_cases hj0:j=0
  · have hv:countCell m j=2:=(marker_iff m j).mpr hj0
    have hrow:row 3 (countCell 0 i) (countCell m j)=
      ⟨3,[countCell 0 i,countCell m j,1,0,1,0]⟩:=by simp [row,hu,hv]
    rw [hrow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj hh,put_same,put_same]
    simp [moveHead,hj0]
  · have hv:countCell m j≠2:=by rw [ne_eq,marker_iff];exact hj0
    have hrow:row 3 (countCell 0 i) (countCell m j)=
      ⟨3,[countCell 0 i,countCell m j,1,0,0,0]⟩:=by simp [row,hu,hv]
    rw [hrow,apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ hi hj hh,put_same,put_same]
    simp [moveHead]

theorem rewind_all (F:Bits) (T m h i j k:Nat) (hi:i≤T) (hj:j≤T) (hk:k≤i)
    (hh:h≤F.length+1):
    iterate (step .search (some code) F) (cfg T 3 h i j (countCell 0) (countCell m)) k=
      cfg T 3 h (i-k) (j-k) (countCell 0) (countCell m):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iterate,ih (by omega),rewind_step _ _ _ _ _ _ (by omega) (by omega) (by omega) hh]
    congr 1

theorem finish (F:Bits) (T m h:Nat) (hh:h≤F.length+1):
    step .search (some code) F (cfg T 3 h 0 0 (countCell 0) (countCell m))=
      cfg T 4 h 0 0 (countCell 0) (countCell m):=by
  rw [step_exact _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 3 (countCell 0 0) (countCell m 0)=
    ⟨4,[countCell 0 0,countCell m 0,1,1,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) hh,put_same,put_same]
  rfl

/-- Genuine actual destructive unary division-by-two from a supplied
physical marked register. Original register clears; destination becomes
floor(n/2), both heads return to origin, and external input is untouched. -/
theorem halve_run (F:Bits) (T n h:Nat) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some code) F) (cfg T 0 h 0 0 (countCell n) (countCell 0)) (2*n+4)=
      cfg T 4 h 0 0 (countCell 0) (countCell (n/2)):=by
  let G:=step .search (some code) F
  have h0:iterate G (cfg T 0 h 0 0 (countCell n) (countCell 0)) 1=processCfg T n h 0:=start F T n h hh
  have h1:iterate G (processCfg T n h 0) n=processCfg T n h n:=
    process_all F T n h n (Nat.le_refl _) hT hh
  have h2:iterate G (processCfg T n h n) 1=
      cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2)):=end_process F T n h hT hh
  have h3:iterate G (cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2))) (n+1)=
      cfg T 3 h 0 0 (countCell 0) (countCell (n/2)):=by
    have h:=rewind_all F T (n/2) h (n+1) (n/2+1) (n+1) hT (by omega) (Nat.le_refl _) hh
    simpa [show n/2+1-(n+1)=0 by omega] using h
  have h4:iterate G (cfg T 3 h 0 0 (countCell 0) (countCell (n/2))) 1=
      cfg T 4 h 0 0 (countCell 0) (countCell (n/2)):=finish F T (n/2) h hh
  change iterate G _ (2*n+4)=_
  rw [show 2*n+4=(((1+n)+1)+(n+1))+1 by omega,
    iterate_add G _ (((1+n)+1)+(n+1)) 1,
    iterate_add G _ ((1+n)+1) (n+1),
    iterate_add G _ (1+n) 1,
    iterate_add G _ 1 n,h0,h1,h2,h3,h4]


/-- Number of destructive unary halving passes before register length
is at most one; this is exact binary log2. -/
def rounds (n:Nat):Nat:=
  if h:2≤n then rounds (n/2)+1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem rounds_exact (n:Nat):rounds n=n.log2:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [rounds,Nat.log2_def]
    split
    next h=>rw [ih (n/2) (Nat.div_lt_self (by omega) (by decide))]
    next h=>rfl

/-- Sum of the exact actual per-pass costs 2m+4 until length≤1.
This excludes future alternating-driver and initial header loading
overheads, but bounds the actual halving work itself linearly. -/
def halvingWork (n:Nat):Nat:=
  if h:2≤n then 2*n+4+halvingWork (n/2) else 0
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem halvingWork_bound (n:Nat):halvingWork n≤8*n:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    rw [halvingWork]
    split
    next h=>
      have he:=ih (n/2) (Nat.div_lt_self (by omega) (by decide))
      omega
    next h=>omega

def widthFromHalves (q:Nat):Nat:=rounds (q+1)+1
def modeFromHalves (q:Nat):Bool:=decide (widthFromHalves (q+2)=widthFromHalves q+1)

theorem widthFromHalves_exact (q:Nat):widthFromHalves q=width q:=by
  simp [widthFromHalves,rounds_exact,width]

theorem modeFromHalves_exact (q:Nat):modeFromHalves q=RowPadNative1333.widenPad q:=by
  unfold modeFromHalves RowPadNative1333.widenPad
  rw [widthFromHalves_exact,widthFromHalves_exact]

/-- A single-width alternative for the mode: growth occurs exactly
when q+3 crosses the next power represented by the old width. -/
theorem mode_threshold (q:Nat) (hq:0<q):
    RowPadNative1333.widenPad q=decide (2^(width q)≤q+3):=by
  apply Bool.eq_iff_iff.mpr
  simp only [RowPadNative1333.widenPad,decide_eq_true_eq]
  have h:width q≤(q+3).log2 ↔ 2^(width q)≤q+3:=Nat.le_log2 (by omega)
  rw [←h]
  rcases RowPadNative1333.width_delta q hq with h0|h1
  · have he:(q+3).log2+1=width q:=h0
    constructor <;> intro hh <;> omega
  · have he:(q+3).log2+1=width q+1:=h1
    constructor <;> intro hh <;> omega

def control (n T h:Nat) (F:Bits):Bool:=
  decide (iterate (step .search (some code) F) (cfg T 0 h 0 0 (countCell n) (countCell 0)) (2*n+4)=
    cfg T 4 h 0 0 (countCell 0) (countCell (n/2)))

#eval control 0 1 0 []
#eval control 1 2 1 [true,false]
#eval control 2 3 1 [true]
#eval control 3 4 2 [false,true]
#eval control 7 8 3 [true,false]
#eval control 8 9 2 [false,true,true]
#eval control 31 32 0 []
#eval (List.range 40).all (fun q=>widthFromHalves q==width q && modeFromHalves q==RowPadNative1333.widenPad q)

example:control 0 1 0 []=true:=by native_decide
example:control 1 2 1 [true,false]=true:=by native_decide
example:control 2 3 1 [true]=true:=by native_decide
example:control 3 4 2 [false,true]=true:=by native_decide
example:control 7 8 3 [true,false]=true:=by native_decide
example:control 8 9 2 [false,true,true]=true:=by native_decide
example:control 31 32 0 []=true:=by native_decide
example:(List.range 40).all (fun q=>widthFromHalves q==width q && modeFromHalves q==RowPadNative1333.widenPad q)=true:=by native_decide


/-- The opposite-tape native pass, swapping actual scanned work trits
and actual write/move action fields, not merely renaming outputs. -/
def flipRow (r:Row):Row:=
  ⟨r.dest,[r.actions.getD 1 0,r.actions.getD 0 0,
    r.actions.getD 2 1,r.actions.getD 4 1,r.actions.getD 3 1,r.actions.getD 5 0]⟩

def mirrorCode:Code:=⟨4,(List.range (4*36)).map (fun j=>flipRow (row (j/36) (j%3) (j%9/3)))⟩

def flipCfg (c:Config):Config:=
  {c with workHeads:=c.workHeads.reverse,workCells:=c.workCells.reverse}

theorem flip_cfg (T s h i j:Nat) (f g:Nat→Nat):
    flipCfg (cfg T s h i j f g)=cfg T s h j i g f:=rfl

theorem mirror_legal:Legal .search mirrorCode:=by
  refine ⟨by decide,by simp [mirrorCode,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<144:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2∨j/36=3:=by omega
  have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  have hv:j%3=0∨j%3=1∨j%3=2:=by omega
  rcases hs with hs|hs|hs|hs <;> rcases hu with hu|hu|hu <;>
    rcases hv with hv|hv|hv <;> rw [hs,hu,hv] <;> decide

theorem mirror_rule (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    actualRule .search mirrorCode F (cfg T s h j i g f)=flipRow (row s (f i) (g j)):=by
  unfold actualRule
  rw [scanned _ _ _ _ _ _ _ hj hi]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (cfg T s h j i g f).state
      (inputSymbol F (cfg T s h j i g f).inputHead) [g j,f i]=
      s*36+(inputSymbol F h*9+g j*3+f i):=by
    simp [cfg,rowIndex,search_scans,scanCode]
    omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+g j*3+f i)<4*36:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+g j*3+f i))/36=s:=by omega
  have hu:(s*36+(inputSymbol F h*9+g j*3+f i))%9/3=g j:=by omega
  have hv:(s*36+(inputSymbol F h*9+g j*3+f i))%3=f i:=by omega
  simp [mirrorCode,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hu,hv]

theorem flip_apply (F:Bits) (T s h i j:Nat) (f g:Nat→Nat) (r:Row):
    applyRow .search F (cfg T s h j i g f) (flipRow r)=
      flipCfg (applyRow .search F (cfg T s h i j f g) r):=by
  simp [applyRow,flipRow,flipCfg,cfg,tapes,List.range_succ,List.getD_eq_getElem?_getD]

theorem mirror_step (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<4) (hf:f i<3) (hg:g j<3):
    step .search (some mirrorCode) F (flipCfg (cfg T s h i j f g))=
      flipCfg (step .search (some code) F (cfg T s h i j f g)):=by
  rw [flip_cfg]
  rw [step,step]
  change (if s<4 then _ else _) = flipCfg (if s<4 then _ else _)
  rw [if_pos hs,if_pos hs,mirror_rule _ _ _ _ _ _ _ _ hi hj hs hf hg,
    actual_rule _ _ _ _ _ _ _ _ hi hj hs hf hg,flip_apply]

theorem mirror_start (F:Bits) (T n h:Nat) (hh:h≤F.length+1):
    step .search (some mirrorCode) F (flipCfg (cfg T 0 h 0 0 (countCell n) (countCell 0)))=
      flipCfg (processCfg T n h 0):=by
  rw [mirror_step _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _),
    start _ _ _ _ hh]

theorem mirror_process_step (F:Bits) (T n h k:Nat)
    (hk:k<n) (hT:n+1≤T) (hh:h≤F.length+1):
    step .search (some mirrorCode) F (flipCfg (processCfg T n h k))=
      flipCfg (processCfg T n h (k+1)):=by
  have hs:phase k<4:=by unfold phase;split <;> omega
  change step .search (some mirrorCode) F
      (flipCfg (cfg T (phase k) h (k+1) (k/2+1) (sourceCell n k) (countCell (k/2))))=_
  rw [mirror_step _ _ _ _ _ _ _ _ (by omega) (by omega) hs (source_lt _ _ _) (count_lt _ _)]
  exact congrArg flipCfg (process_step F T n h k hk hT hh)

theorem mirror_process_all (F:Bits) (T n h k:Nat) (hk:k≤n) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some mirrorCode) F) (flipCfg (processCfg T n h 0)) k=
      flipCfg (processCfg T n h k):=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),mirror_process_step _ _ _ _ _ (by omega) hT hh]

theorem mirror_end (F:Bits) (T n h:Nat) (hT:n+1≤T) (hh:h≤F.length+1):
    step .search (some mirrorCode) F (flipCfg (processCfg T n h n))=
      flipCfg (cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2))):=by
  have hs:phase n<4:=by unfold phase;split <;> omega
  change step .search (some mirrorCode) F
      (flipCfg (cfg T (phase n) h (n+1) (n/2+1) (sourceCell n n) (countCell (n/2))))=_
  rw [mirror_step _ _ _ _ _ _ _ _ hT (by omega) hs (source_lt _ _ _) (count_lt _ _)]
  exact congrArg flipCfg (end_process F T n h hT hh)

theorem mirror_rewind_all (F:Bits) (T m h i j k:Nat) (hi:i≤T) (hj:j≤T) (hk:k≤i)
    (hh:h≤F.length+1):
    iterate (step .search (some mirrorCode) F)
      (flipCfg (cfg T 3 h i j (countCell 0) (countCell m))) k=
      flipCfg (cfg T 3 h (i-k) (j-k) (countCell 0) (countCell m)):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iterate,ih (by omega),mirror_step _ _ _ _ _ _ _ _ (by omega) (by omega) (by decide)
      (count_lt _ _) (count_lt _ _),rewind_step _ _ _ _ _ _ (by omega) (by omega) (by omega) hh]
    congr 2

theorem mirror_finish (F:Bits) (T m h:Nat) (hh:h≤F.length+1):
    step .search (some mirrorCode) F (flipCfg (cfg T 3 h 0 0 (countCell 0) (countCell m)))=
      flipCfg (cfg T 4 h 0 0 (countCell 0) (countCell m)):=by
  rw [mirror_step _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _),
    finish _ _ _ _ hh]

/-- Both physical orientations now have exact native halving passes.
The half produced on tape one can be next consumed by mirrorCode
without copying its data or restoring a second register. -/
theorem mirror_halve_run (F:Bits) (T n h:Nat) (hT:n+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some mirrorCode) F) (cfg T 0 h 0 0 (countCell 0) (countCell n)) (2*n+4)=
      cfg T 4 h 0 0 (countCell (n/2)) (countCell 0):=by
  let G:=step .search (some mirrorCode) F
  have h0:iterate G (flipCfg (cfg T 0 h 0 0 (countCell n) (countCell 0))) 1=
      flipCfg (processCfg T n h 0):=mirror_start F T n h hh
  have h1:iterate G (flipCfg (processCfg T n h 0)) n=flipCfg (processCfg T n h n):=
    mirror_process_all F T n h n (Nat.le_refl _) hT hh
  have h2:iterate G (flipCfg (processCfg T n h n)) 1=
      flipCfg (cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2))):=mirror_end F T n h hT hh
  have h3:iterate G (flipCfg (cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2)))) (n+1)=
      flipCfg (cfg T 3 h 0 0 (countCell 0) (countCell (n/2))):=by
    have he:=mirror_rewind_all F T (n/2) h (n+1) (n/2+1) (n+1) hT (by omega) (Nat.le_refl _) hh
    simpa [show n/2+1-(n+1)=0 by omega] using he
  have h4:iterate G (flipCfg (cfg T 3 h 0 0 (countCell 0) (countCell (n/2)))) 1=
      flipCfg (cfg T 4 h 0 0 (countCell 0) (countCell (n/2))):=mirror_finish F T (n/2) h hh
  change iterate G (flipCfg (cfg T 0 h 0 0 (countCell n) (countCell 0))) (2*n+4)=_
  rw [show 2*n+4=(((1+n)+1)+(n+1))+1 by omega,
    iterate_add G _ (((1+n)+1)+(n+1)) 1,
    iterate_add G _ ((1+n)+1) (n+1),
    iterate_add G _ (1+n) 1,
    iterate_add G _ 1 n,h0,h1,h2,h3,h4]
  rfl


theorem halve_live (F:Bits) (T n h j:Nat) (hT:n+1≤T) (hh:h≤F.length+1)
    (hj:j<2*n+4):
    (iterate (step .search (some code) F) (cfg T 0 h 0 0 (countCell n) (countCell 0)) j).state<code.q:=by
  let G:=step .search (some code) F
  have h0:iterate G (cfg T 0 h 0 0 (countCell n) (countCell 0)) 1=processCfg T n h 0:=start F T n h hh
  have h1:iterate G (processCfg T n h 0) n=processCfg T n h n:=
    process_all F T n h n (Nat.le_refl _) hT hh
  have h2:iterate G (processCfg T n h n) 1=
      cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2)):=end_process F T n h hT hh
  change (iterate G _ j).state<code.q
  by_cases hz:j=0
  · subst j;change 0<4;decide
  · by_cases h':j≤1+n
    · rw [show j=1+(j-1) by omega,iterate_add,h0,process_all _ _ _ _ _ (by omega) hT hh]
      change phase (j-1)<4
      unfold phase;split <;> omega
    · let k:=j-(1+n+1)
      have hk:k≤n+1:=by dsimp [k];omega
      rw [show j=(1+n+1)+k by dsimp [k];omega,
        iterate_add G _ (1+n+1) k,iterate_add G _ (1+n) 1,
        iterate_add G _ 1 n,h0,h1,h2,
        rewind_all F T (n/2) h (n+1) (n/2+1) k hT (by omega) hk hh]
      change 3<4
      decide

theorem halve_first (F:Bits) (T n h B:Nat) (hT:n+1≤T) (hh:h≤F.length+1)
    (hB:2*n+4≤B):
    firstTerminal (step .search (some code) F) code.q (cfg T 0 h 0 0 (countCell n) (countCell 0)) B=
      some (2*n+4):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>halve_live F T n h j hT hh hj⟩
  rw [halve_run _ _ _ _ hT hh]
  exact Nat.le_refl _

theorem mirror_halve_live (F:Bits) (T n h j:Nat) (hT:n+1≤T) (hh:h≤F.length+1)
    (hj:j<2*n+4):
    (iterate (step .search (some mirrorCode) F) (cfg T 0 h 0 0 (countCell 0) (countCell n)) j).state<mirrorCode.q:=by
  let G:=step .search (some mirrorCode) F
  have h0:iterate G (flipCfg (cfg T 0 h 0 0 (countCell n) (countCell 0))) 1=
      flipCfg (processCfg T n h 0):=mirror_start F T n h hh
  have h1:iterate G (flipCfg (processCfg T n h 0)) n=flipCfg (processCfg T n h n):=
    mirror_process_all F T n h n (Nat.le_refl _) hT hh
  have h2:iterate G (flipCfg (processCfg T n h n)) 1=
      flipCfg (cfg T 3 h (n+1) (n/2+1) (countCell 0) (countCell (n/2))):=mirror_end F T n h hT hh
  change (iterate G (flipCfg (cfg T 0 h 0 0 (countCell n) (countCell 0))) j).state<mirrorCode.q
  by_cases hz:j=0
  · subst j;change 0<4;decide
  · by_cases h':j≤1+n
    · rw [show j=1+(j-1) by omega,iterate_add,h0,mirror_process_all _ _ _ _ _ (by omega) hT hh]
      change phase (j-1)<4
      unfold phase;split <;> omega
    · let k:=j-(1+n+1)
      have hk:k≤n+1:=by dsimp [k];omega
      rw [show j=(1+n+1)+k by dsimp [k];omega,
        iterate_add G _ (1+n+1) k,iterate_add G _ (1+n) 1,
        iterate_add G _ 1 n,h0,h1,h2,
        mirror_rewind_all F T (n/2) h (n+1) (n/2+1) k hT (by omega) hk hh]
      change 3<4
      decide

theorem mirror_halve_first (F:Bits) (T n h B:Nat) (hT:n+1≤T) (hh:h≤F.length+1)
    (hB:2*n+4≤B):
    firstTerminal (step .search (some mirrorCode) F) mirrorCode.q
      (cfg T 0 h 0 0 (countCell 0) (countCell n)) B=some (2*n+4):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>mirror_halve_live F T n h j hT hh hj⟩
  rw [mirror_halve_run _ _ _ _ hT hh]
  exact Nat.le_refl _

def mirrorControl (n T h:Nat) (F:Bits):Bool:=
  decide (iterate (step .search (some mirrorCode) F) (cfg T 0 h 0 0 (countCell 0) (countCell n))
    (2*n+4)=cfg T 4 h 0 0 (countCell (n/2)) (countCell 0))
#eval mirrorControl 0 1 0 []
#eval mirrorControl 7 8 3 [true,false]
#eval mirrorControl 8 9 2 [false,true,true]
#eval firstTerminal (step .search (some mirrorCode) [true]) mirrorCode.q
  (cfg 8 0 1 0 0 (countCell 0) (countCell 7)) 30
example:mirrorControl 0 1 0 []=true:=by native_decide
example:mirrorControl 7 8 3 [true,false]=true:=by native_decide
example:mirrorControl 8 9 2 [false,true,true]=true:=by native_decide
example:firstTerminal (step .search (some mirrorCode) [true]) mirrorCode.q
  (cfg 8 0 1 0 0 (countCell 0) (countCell 7)) 30=some 18:=by native_decide

#print axioms halve_first
#print axioms mirror_halve_first

#print axioms mirror_legal
#print axioms mirror_step
#print axioms mirror_halve_run

#print axioms rounds_exact
#print axioms halvingWork_bound
#print axioms widthFromHalves_exact
#print axioms modeFromHalves_exact
#print axioms mode_threshold

#print axioms code_legal
#print axioms actual_rule
#print axioms process_step
#print axioms halve_run
end ATG.PaperII.UnaryHalve1349
