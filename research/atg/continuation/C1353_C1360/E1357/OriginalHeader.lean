import UnaryHalve
import WidthRegister
/-! Native loader for the actual unary state header. On raw `1^q 0 ++ D`,
form the q+1 counter and the empty destination, each with genuine origin
marker, rewind both heads, and stop with the input at the old body. -/
namespace ATG.PaperII.OriginalHeader1357
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.StatusStrip1308 (tab tab_get tab_set put put_same blank iterate_add)
open ATG.PaperII.RowPadNative1333 (countCell count_lt count_mark)
open ATG.PaperII.UnaryHalve1349 (cfg scanned grow marker_iff)
open ATG.PaperII.WidthRegister1341 (widthHeader header_true header_false count_start tab_blank)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate firstTerminal firstTerminal_exact)
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def row (s a u v:Nat):Row:=
  if s=0 then ⟨1,[2,2,2,2,1,0]⟩
  else if s=1 then
    if a=2 then ⟨1,[1,v,2,2,1,0]⟩
    else if a=1 then ⟨2,[1,v,2,0,1,0]⟩
    else ⟨4,[u,v,1,1,1,0]⟩
  else if u=2 then ⟨3,[u,v,1,1,1,0]⟩
  else ⟨2,[u,v,1,0,1,0]⟩

def code:Code:=⟨3,(List.range 108).map (fun j=>row (j/36) (j%36/9) (j%9/3) (j%3))⟩

theorem code_legal:Legal .search code:=by
  refine ⟨by decide,by simp [code,search_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have h:j<108:=List.mem_range.mp hj
  have hs:j/36=0∨j/36=1∨j/36=2:=by omega
  have ha:j%36/9=0∨j%36/9=1∨j%36/9=2∨j%36/9=3:=by omega
  have hu:j%9/3=0∨j%9/3=1∨j%9/3=2:=by omega
  have hv:j%3=0∨j%3=1∨j%3=2:=by omega
  rcases hs with hs|hs|hs <;> rcases ha with ha|ha|ha|ha <;>
    rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;>
    rw [hs,ha,hu,hv] <;> decide

theorem initial_exact (T:Nat):initial .search (some code) T=cfg T 0 0 0 0 blank blank:=by
  simp [initial,code,cfg,tapes,tab_blank,List.replicate_succ]

theorem rule_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<3) (hf:f i<3) (hg:g j<3):
    actualRule .search code F (cfg T s h i j f g)=row s (inputSymbol F h) (f i) (g j):=by
  unfold actualRule
  rw [scanned _ _ _ _ _ _ _ hi hj]
  have hInput:=inputSymbol_bound F h
  have he:rowIndex .search (cfg T s h i j f g).state
      (inputSymbol F (cfg T s h i j f g).inputHead) [f i,g j]=
      s*36+(inputSymbol F h*9+f i*3+g j):=by
    simp [cfg,rowIndex,search_scans,scanCode]
    omega
  rw [he]
  have hb:s*36+(inputSymbol F h*9+f i*3+g j)<108:=by omega
  have hdiv:(s*36+(inputSymbol F h*9+f i*3+g j))/36=s:=by omega
  have ha:(s*36+(inputSymbol F h*9+f i*3+g j))%36/9=inputSymbol F h:=by omega
  have hu:(s*36+(inputSymbol F h*9+f i*3+g j))%9/3=f i:=by omega
  have hv:(s*36+(inputSymbol F h*9+f i*3+g j))%3=g j:=by omega
  have ha' : (inputSymbol F h*9+f i*3+g j)%36/9=inputSymbol F h:=by omega
  simp [code,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,ha,ha',hu,hv]

theorem step_exact (F:Bits) (T s h i j:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T) (hs:s<3) (hf:f i<3) (hg:g j<3):
    step .search (some code) F (cfg T s h i j f g)=
      applyRow .search F (cfg T s h i j f g) (row s (inputSymbol F h) (f i) (g j)):=by
  rw [step]
  change (if s<3 then _ else _) = _
  rw [if_pos hs,rule_exact _ _ _ _ _ _ _ _ hi hj hs hf hg]

theorem apply_exact (F:Bits) (T s h i j d u v mi mj mh:Nat) (f g:Nat→Nat)
    (hi:i≤T) (hj:j≤T):
    applyRow .search F (cfg T s h i j f g) ⟨d,[u,v,mh,mi,mj,0]⟩=
      cfg T d (moveInput F.length h mh) (moveHead i mi) (moveHead j mj) (put f i u) (put g j v):=by
  simp [applyRow,cfg,tapes,List.range_succ,appendAction,
    tab_set _ _ _ _ hi,tab_set _ _ _ _ hj]

theorem start (D:Bits) (q T:Nat):
    step .search (some code) (widthHeader q++D) (initial .search (some code) T)=
      cfg T 1 1 1 0 (countCell 0) (countCell 0):=by
  rw [initial_exact,step_exact _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (by decide) (by decide)]
  rw [show row 0 (inputSymbol (widthHeader q++D) 0) (blank 0) (blank 0)=⟨1,[2,2,2,2,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),count_start]
  simp [moveInput,moveHead]

theorem load_step (D:Bits) (q k T:Nat) (hk:k<q) (hT:q+1≤T):
    step .search (some code) (widthHeader q++D) (cfg T 1 (k+1) (k+1) 0 (countCell k) (countCell 0))=
      cfg T 1 (k+2) (k+2) 0 (countCell (k+1)) (countCell 0):=by
  have hi:k+1≤T:=by omega
  rw [step_exact _ _ _ _ _ _ _ _ hi (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _),header_true D q k hk]
  rw [show row 1 2 (countCell k (k+1)) (countCell 0 0)=⟨1,[1,countCell 0 0,2,2,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi (Nat.zero_le _),grow,put_same]
  have hh:k+2≤(widthHeader q++D).length+1:=by simp [widthHeader];omega
  have hm:k+1≤(widthHeader q).length+D.length:=by simp [widthHeader];omega
  simp [moveInput,moveHead,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem load_all (D:Bits) (q k T:Nat) (hk:k≤q) (hT:q+1≤T):
    iterate (step .search (some code) (widthHeader q++D))
      (cfg T 1 1 1 0 (countCell 0) (countCell 0)) k=
      cfg T 1 (k+1) (k+1) 0 (countCell k) (countCell 0):=by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [iterate,ih (by omega),load_step D q k T (by omega) hT]

theorem delimiter (D:Bits) (q T:Nat) (hT:q+1≤T):
    step .search (some code) (widthHeader q++D) (cfg T 1 (q+1) (q+1) 0 (countCell q) (countCell 0))=
      cfg T 2 (q+2) q 0 (countCell (q+1)) (countCell 0):=by
  rw [step_exact _ _ _ _ _ _ _ _ hT (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _),header_false D q]
  rw [show row 1 1 (countCell q (q+1)) (countCell 0 0)=⟨2,[1,countCell 0 0,2,0,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT (Nat.zero_le _),grow,put_same]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hm:q+1≤(widthHeader q).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem rewind_step (D:Bits) (q i T:Nat) (hi:0<i) (hq:i≤q) (hT:q+1≤T):
    step .search (some code) (widthHeader q++D) (cfg T 2 (q+2) i 0 (countCell (q+1)) (countCell 0))=
      cfg T 2 (q+2) (i-1) 0 (countCell (q+1)) (countCell 0):=by
  have hit:i≤T:=by omega
  rw [step_exact _ _ _ _ _ _ _ _ hit (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  have hu:countCell (q+1) i≠2:=by rw [ne_eq,marker_iff];omega
  rw [show row 2 (inputSymbol (widthHeader q++D) (q+2)) (countCell (q+1) i) (countCell 0 0)=
    ⟨2,[countCell (q+1) i,countCell 0 0,1,0,1,0]⟩ by simp [row,hu],
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ hit (Nat.zero_le _),put_same,put_same]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hm:q+1≤(widthHeader q).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,Nat.min_eq_right hh,Nat.min_eq_right hm]

theorem rewind_all (D:Bits) (q i k T:Nat) (hi:i≤q) (hk:k≤i) (hT:q+1≤T):
    iterate (step .search (some code) (widthHeader q++D))
      (cfg T 2 (q+2) i 0 (countCell (q+1)) (countCell 0)) k=
      cfg T 2 (q+2) (i-k) 0 (countCell (q+1)) (countCell 0):=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [iterate,ih (by omega),rewind_step D q (i-k) T (by omega) (by omega) hT]
    congr 1

theorem finish (D:Bits) (q T:Nat):
    step .search (some code) (widthHeader q++D) (cfg T 2 (q+2) 0 0 (countCell (q+1)) (countCell 0))=
      cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
  rw [step_exact _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) (by decide) (count_lt _ _) (count_lt _ _)]
  rw [show row 2 (inputSymbol (widthHeader q++D) (q+2)) (countCell (q+1) 0) (countCell 0 0)=
    ⟨3,[countCell (q+1) 0,countCell 0 0,1,1,1,0]⟩ by rfl,
    apply_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.zero_le _) (Nat.zero_le _),put_same,put_same]
  have hh:q+2≤(widthHeader q++D).length+1:=by simp [widthHeader]
  have hm:q+1≤(widthHeader q).length+D.length:=by simp [widthHeader]
  simp [moveInput,moveHead,Nat.min_eq_right hh,Nat.min_eq_right hm]

def loadTime (q:Nat):Nat:=2*q+3

theorem loader_run (D:Bits) (q T:Nat) (hT:q+1≤T):
    iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T)
      (loadTime q)=cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
  let G:=step .search (some code) (widthHeader q++D)
  have h0:iterate G (initial .search (some code) T) 1=cfg T 1 1 1 0 (countCell 0) (countCell 0):=start D q T
  have h1:=load_all D q q T (Nat.le_refl _) hT
  have h2:iterate G (cfg T 1 (q+1) (q+1) 0 (countCell q) (countCell 0)) 1=
      cfg T 2 (q+2) q 0 (countCell (q+1)) (countCell 0):=delimiter D q T hT
  have h3:iterate G (cfg T 2 (q+2) q 0 (countCell (q+1)) (countCell 0)) q=
      cfg T 2 (q+2) 0 0 (countCell (q+1)) (countCell 0):=by
    simpa using rewind_all D q q q T (Nat.le_refl _) (Nat.le_refl _) hT
  have h4:iterate G (cfg T 2 (q+2) 0 0 (countCell (q+1)) (countCell 0)) 1=
      cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0):=finish D q T
  change iterate G _ (loadTime q)=_
  rw [show loadTime q=(((1+q)+1)+q)+1 by unfold loadTime;omega,iterate_add,iterate_add,iterate_add,iterate_add,h0,h1,h2,h3,h4]

theorem loader_live (D:Bits) (q T j:Nat) (hT:q+1≤T) (hj:j<loadTime q):
    (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) j).state<code.q:=by
  let G:=step .search (some code) (widthHeader q++D)
  have h0:iterate G (initial .search (some code) T) 1=cfg T 1 1 1 0 (countCell 0) (countCell 0):=start D q T
  have h1:=load_all D q q T (Nat.le_refl _) hT
  have h2:iterate G (cfg T 1 (q+1) (q+1) 0 (countCell q) (countCell 0)) 1=
      cfg T 2 (q+2) q 0 (countCell (q+1)) (countCell 0):=delimiter D q T hT
  have hj':j<2*q+3:=hj
  change (iterate G (initial .search (some code) T) j).state<code.q
  by_cases h:j=0
  · subst j
    rw [iterate,initial_exact]
    change 0<3
    decide
  · by_cases h':j≤q+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,load_all D q _ T (by omega) hT]
      change 1<3
      decide
    · let k:=j-(1+q+1)
      have hk:k≤q:=by dsimp [k];omega
      rw [show j=(1+q+1)+k by dsimp [k];omega,
        iterate_add,iterate_add,iterate_add,h0,h1,h2,rewind_all D q q k T (Nat.le_refl _) hk hT]
      change 2<3
      decide

/-- Genuinely raw native descriptor header, not a separately supplied unary width. -/
theorem raw_descriptor_run (H:Code) (T:Nat) (hT:H.q+1≤T):
    iterate (step .search (some code)
      (List.replicate H.q true++false::bodyBits .search H.q H.rows))
      (initial .search (some code) T) (loadTime H.q)=
      cfg T 3 (H.q+2) 0 0 (countCell (H.q+1)) (countCell 0):=by
  simpa [widthHeader,List.append_assoc] using loader_run (bodyBits .search H.q H.rows) H.q T hT

def control (q T:Nat) (D:Bits):Bool:=
  decide (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) (loadTime q)=
    cfg T 3 (q+2) 0 0 (countCell (q+1)) (countCell 0)) &&
  (List.range (loadTime q)).all (fun j=> (iterate (step .search (some code) (widthHeader q++D)) (initial .search (some code) T) j).state<3)
example : control 0 1 []=true := by native_decide
example : control 1 2 [true,false]=true := by native_decide
example : control 2 3 [false,true]=true := by native_decide
example : control 7 8 [true,true,false]=true := by native_decide
example : control 15 16 []=true := by native_decide

theorem loader_first (D:Bits) (q T B:Nat) (hT:q+1≤T) (hB:loadTime q≤B):
    firstTerminal (step .search (some code) (widthHeader q++D)) code.q (initial .search (some code) T) B=
      some (loadTime q):=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨hB,?_,fun j hj=>loader_live D q T j hT hj⟩
  rw [loader_run D q T hT]
  exact Nat.le_refl _

#print axioms loader_first
#print axioms loader_live
#print axioms raw_descriptor_run
#print axioms loader_run
#print axioms code_legal
end ATG.PaperII.OriginalHeader1357
