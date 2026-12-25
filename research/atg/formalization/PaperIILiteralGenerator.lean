import PaperIIFixedInput
/-! Actual literal key generation, with source word on work tape one,
all other tapes blank, and all heads reset. No input dependence.
This is useful for literal data already represented at synthesis, not
an evaluator of an arbitrary higher-degree FP program. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.LiteralGenerator
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteList
open ATG.PaperII.GeneratedList ATG.PaperII.DynamicStages
open ATG.PaperII.Comparator ATG.PaperII.KeyMove
abbrev Bits := PaperI.Native.Bits

def q (w : Bits) := 2*w.length+1
def actions (v mv : Nat) : List Nat := [0,v,0,0,0,1,1,mv,1,1,1]
def row (w : Bits) (s : Nat) : Row :=
  if s<w.length then ⟨s+1,actions (trit (w.getD s false)) 2⟩
  else ⟨s+1,actions (symbol w (2*w.length-s)) (if s<2*w.length then 0 else 1)⟩
def code (w : Bits) : Code :=
  ⟨q w,(List.range (q w*972)).map (fun j=>row w (j/972))⟩

theorem row_legal (w : Bits) (s : Nat) (hs:s<q w) :
    rowOK .decision (q w) (row w s)=true := by
  apply (rowOK_iff _ _ _).mpr
  unfold row
  split
  · have h:=trit_lt (w.getD s false)
    refine ⟨by change s+1≤q w+1; omega,rfl,?_⟩
    intro a ha
    simp only [actions,List.mem_cons,List.not_mem_nil,or_false] at ha
    omega
  · have h:=symbol_lt w (2*w.length-s)
    split <;> simp [actions,fields] <;> omega

theorem code_legal (w : Bits) : Legal .decision (code w) := by
  refine ⟨by simp [code,q],by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  apply row_legal
  exact (Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr (List.mem_range.mp hj)

def cfg (T s h : Nat) (cells : List Nat) : Config :=
  ⟨s,0,[0,h,0,0,0],[List.replicate (T+1) 0,cells,List.replicate (T+1) 0,
      List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

def loaded (w : Bits) (T i : Nat) : Config := cfg T i i (tapeLoaded w T i)
def rewinding (w : Bits) (T i : Nat) : Config :=
  cfg T (2*w.length-i) i (Comparator.tape w T)

theorem cfg_origin (w : Bits) (T : Nat) :
    initial .decision (some (code w)) T=loaded w T 0 := by
  have hc:=code_legal w
  have hn:(code w).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=hc.2.1
    rw [h] at hl
    simp [decision_scans] at hl
    have := hc.1
    omega
  simp [initial,hn,loaded,cfg,tapeLoaded,tapes]

theorem actual_row (w F : Bits) (c : Config)
    (hs:c.state<q w) (hw:∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (code w) F c=row w c.state := by
  have hidx:=rowIndex_bound .decision (q w) c.state (inputSymbol F c.inputHead)
    (scannedWork .decision c) hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj:j<q w*972 := by simpa [j,decision_scans] using hidx
  have hb:scanCode (inputSymbol F c.inputHead) (scannedWork .decision c)<972 := by
    have hh:=scanCode_bound (inputSymbol F c.inputHead) (scannedWork .decision c) hw
    have hl:(scannedWork .decision c).length=5 := by simp [scannedWork,tapes]
    rw [hl] at hh
    have hu:=inputSymbol_bound F c.inputHead
    omega
  have hd:j/972=c.state := by
    dsimp [j,rowIndex]; rw [decision_scans]
    omega
  unfold actualRule code
  change ((List.range (q w*972)).map (fun j=>row w (j/972))).getD j _=_
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hj,hd]

theorem scanned_cfg (T s h : Nat) (cells : List Nat) :
    scannedWork .decision (cfg T s h cells)=[0,cells.getD h 0,0,0,0] := by
  simp [scannedWork,cfg,tapes,List.range_succ,List.replicate_succ]

theorem tape_loaded_symbols (w : Bits) (T i : Nat) :
    ∀ a∈tapeLoaded w T i,a<3 := by
  intro a ha
  simp only [tapeLoaded,List.mem_append,List.mem_map,List.mem_replicate] at ha
  rcases ha with ⟨b,_,rfl⟩|⟨_,ha⟩
  · exact trit_lt _
  · subst a; decide

theorem tape_symbols (w : Bits) (T : Nat) :
    ∀ a∈Comparator.tape w T,a<3 := by
  simpa [Comparator.tape,tapeLoaded] using tape_loaded_symbols w T w.length

theorem cfg_scan_valid (T s h : Nat) (cells : List Nat)
    (hc:∀ a∈cells,a<3) : ∀ a∈scannedWork .decision (cfg T s h cells),a<3 := by
  rw [scanned_cfg]
  intro a ha
  have hg:=valid_getD hc h 0 (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl <;> omega

theorem apply_action (F : Bits) (T s h d v mv : Nat) (cells : List Nat) :
    applyRow .decision F (cfg T s h cells) ⟨d,actions v mv⟩ =
      cfg T d (moveHead h mv) (cells.set h v) := by
  simp [applyRow,cfg,actions,tapes,List.range_succ,List.replicate_succ,
    appendAction,moveHead,moveInput]

theorem load_step (w F : Bits) (T i : Nat) (hi:i<w.length) (hT:i≤T) :
    step .decision (some (code w)) F (loaded w T i)=loaded w T (i+1) := by
  have hs:i<q w:=by unfold q; omega
  have hw:=cfg_scan_valid T i i _ (tape_loaded_symbols w T i)
  change (if i<q w then applyRow .decision F (loaded w T i) (actualRule .decision (code w) F (loaded w T i)) else loaded w T i)=_
  rw [if_pos hs]
  change applyRow .decision F (cfg T i i _) (actualRule .decision (code w) F (cfg T i i _))=_
  rw [actual_row w F _ hs hw]
  change applyRow .decision F (cfg T i i _) (row w i)=_
  rw [row,if_pos hi]
  rw [apply_action,tapeLoaded_next w T i hi hT]
  simp [loaded,cfg,moveHead]

theorem load_end (w : Bits) (T : Nat) :
    loaded w T w.length=rewinding w T w.length := by
  simp [loaded,rewinding,cfg,tapeLoaded,Comparator.tape,show 2*w.length-w.length=w.length by omega]

theorem rewind_step (w F : Bits) (T i : Nat) (hi:0<i) (hn:i≤w.length) (hT:w.length≤T) :
    step .decision (some (code w)) F (rewinding w T i)=rewinding w T (i-1) := by
  let s:=2*w.length-i
  have hs:s<q w:=by unfold q; dsimp [s]; omega
  have hw:=cfg_scan_valid T s i _ (tape_symbols w T)
  have hn':¬s<w.length:=by dsimp [s]; omega
  have ht:s<2*w.length:=by dsimp [s]; omega
  have he:2*w.length-s=i:=by dsimp [s]; omega
  change (if s<q w then applyRow .decision F (rewinding w T i) (actualRule .decision (code w) F (rewinding w T i)) else rewinding w T i)=_
  rw [if_pos hs]
  change applyRow .decision F (cfg T s i _) (actualRule .decision (code w) F (cfg T s i _))=_
  rw [actual_row w F _ hs hw]
  change applyRow .decision F (cfg T s i _) (row w s)=_
  rw [row,if_neg hn',he,if_pos ht,apply_action,tape_preserve w T i hT (by omega)]
  simp [rewinding,moveHead,s,cfg]
  omega

theorem finish_step (w F : Bits) (T : Nat) (hT:w.length≤T) :
    step .decision (some (code w)) F (rewinding w T 0)=cfg T (q w) 0 (Comparator.tape w T) := by
  let s:=2*w.length
  have hs:s<q w:=by simp [s,q]
  have hw:=cfg_scan_valid T s 0 _ (tape_symbols w T)
  have hn':¬s<w.length:=by dsimp [s]; omega
  change (if s<q w then applyRow .decision F (rewinding w T 0) (actualRule .decision (code w) F (rewinding w T 0)) else rewinding w T 0)=_
  rw [if_pos hs]
  change applyRow .decision F (cfg T s 0 _) (actualRule .decision (code w) F (cfg T s 0 _))=_
  rw [actual_row w F _ hs hw]
  change applyRow .decision F (cfg T s 0 _) (row w s)=_
  rw [row,if_neg hn',show 2*w.length-s=0 by simp [s],if_neg (by simp [s]),apply_action,
    tape_preserve w T 0 hT (Nat.zero_le _)]
  rfl

theorem final_layout (w : Bits) (T : Nat) (hT:w.length≤T) :
    cfg T (q w) 0 (Comparator.tape w T) =
      shiftConfig (code w).q (initialCfg w [] T) := by
  simp [cfg,code,shiftConfig,initialCfg,KeyMove.cfg,blank_tab,
    symbol_tab T w hT,symbol_tab T [] (Nat.zero_le _),Comparator.tape]

theorem rewind_runs (w F : Bits) (T i : Nat) (hn:i≤w.length) (hT:w.length≤T) :
    Runs (code w) F (rewinding w T i) (i+1) (cfg T (q w) 0 (Comparator.tape w T)) := by
  induction i with
  | zero =>
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (cfg T (q w) 0 (Comparator.tape w T)) _ 0
    · simp [rewinding,cfg,code,q]
    · exact finish_step w F T hT
    · simp [Runs,endAt,tr,makeChain]
  | succ i ih =>
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (rewinding w T i) _ (i+1)
    · simp [rewinding,cfg,code,q]; omega
    · simpa using rewind_step w F T (i+1) (by omega) hn hT
    · exact ih (by omega)

theorem load_runs (w F : Bits) (T i n : Nat) (hT:w.length≤T) (hi:i+n=w.length) :
    Runs (code w) F (loaded w T i) (n+w.length+1) (cfg T (q w) 0 (Comparator.tape w T)) := by
  induction n generalizing i with
  | zero =>
    have he:i=w.length:=by omega
    subst i
    rw [load_end]
    simpa using rewind_runs w F T _ (Nat.le_refl _) hT
  | succ n ih =>
    rw [show n+1+w.length+1=(n+w.length+1)+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (loaded w T (i+1)) _ _
    · simp [loaded,cfg,code,q]; omega
    · exact load_step w F T i (by omega) (by omega)
    · exact ih (i+1) (by omega)

theorem ready_literal (w F : Bits) (T : Nat) (hT:w.length≤T) :
    ready (code w) F T ⟨w,[],2*w.length+1⟩ := by
  refine ⟨by simp,by simpa [K] using hT,?_⟩
  rw [cfg_origin,←final_layout w T hT,show 2*w.length+1=w.length+w.length+1 by omega]
  exact load_runs w F T 0 w.length hT (by omega)

#print axioms row_legal
#print axioms code_legal
#print axioms cfg_origin
#print axioms actual_row
#print axioms scanned_cfg
#print axioms tape_loaded_symbols
#print axioms tape_symbols
#print axioms cfg_scan_valid
#print axioms apply_action
#print axioms load_step
#print axioms load_end
#print axioms rewind_step
#print axioms finish_step
#print axioms final_layout
#print axioms rewind_runs
#print axioms load_runs
#print axioms ready_literal
end ATG.PaperII.LiteralGenerator
