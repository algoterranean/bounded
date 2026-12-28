import InputCopy
namespace Cutoff1247
open PaperI.Native ATG.PaperII.Loader

def pushRow (dest mi : Nat) (b : Bool) : Row :=
  ⟨dest,[0,trit b,0,0,0,mi,1,2,1,1,1]⟩
def holdRow (dest mi : Nat) : Row :=
  ⟨dest,[0,0,0,0,0,mi,1,1,1,1,1]⟩

def prefixRow (s i : Nat) : Row :=
  if s=0 then
    if i=3 then pushRow 1 0 false else pushRow 0 2 true
  else if s=1 then
    if i=0 then holdRow 2 2 else holdRow 1 0
  else if i=3 then pushRow 3 1 true
  else pushRow 2 2 (i=2)

def prefixCode : Code :=
  ⟨3,(List.range (3*scans .decision)).map
    (fun j => prefixRow (j/scans .decision) ((j%scans .decision)/243))⟩

theorem prefixLegal : Legal .decision prefixCode := by
  refine ⟨by decide,by simp [prefixCode],?_⟩
  intro r hr
  simp only [prefixCode,List.mem_map,List.mem_range] at hr
  obtain ⟨j,hj,rfl⟩:=hr
  rw [decision_scans] at hj ⊢
  have hs : j/972<3 := by omega
  have hi : (j%972)/243<4 := by omega
  have hss : j/972=0 ∨ j/972=1 ∨ j/972=2 := by omega
  have hii : (j%972)/243=0 ∨ (j%972)/243=1 ∨ (j%972)/243=2 ∨ (j%972)/243=3 := by omega
  rcases hss with ha|ha|ha <;> rcases hii with hb|hb|hb|hb <;> rw [ha,hb] <;> decide

def pcfg (w o : Bits) (T h s : Nat) : Config :=
  ⟨s,h,[w.length,o.length,0,0,0],
   [tapeLoaded w T w.length,tapeLoaded o T o.length,
    List.replicate (T+1) 0,List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

theorem pcfg_scan (w o : Bits) (T h s : Nat) :
    scannedWork .decision (pcfg w o T h s)=[0,0,0,0,0] := by
  have a := Cutoff1235.blankAt w T w.length (by omega)
  have b := Cutoff1235.blankAt o T o.length (by omega)
  simp [scannedWork,pcfg,tapes,List.range_succ,List.getD_eq_getElem?_getD] at a b ⊢
  exact ⟨a,b⟩

theorem pcfg_rule (w o F : Bits) (T h s : Nat) (hs : s<3) :
    actualRule .decision prefixCode F (pcfg w o T h s) =
      prefixRow s (inputSymbol F h) := by
  have hi:=inputSymbol_bound F h
  unfold actualRule
  rw [pcfg_scan]
  simp only [rowIndex,pcfg,scanCode,List.foldl_cons,List.foldl_nil]
  rw [decision_scans]
  have he : 3 * (3 * (3 * (3 * (3 * inputSymbol F h + 0) + 0) + 0) + 0) + 0 = inputSymbol F h * 243 := by omega
  rw [he]
  have hb : s*972+inputSymbol F h*243<3*972 := by omega
  have hdiv : (s*972+inputSymbol F h*243)/972=s := by omega
  have hmod : ((s*972+inputSymbol F h*243)%972)/243=inputSymbol F h := by omega
  simp [prefixCode,decision_scans,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv]
  rw [show inputSymbol F h * 243 % 972 / 243 = inputSymbol F h by omega]

theorem loaded_append (o : Bits) (b : Bool) (T : Nat) (ht : o.length≤T) :
    (tapeLoaded o T o.length).set o.length (trit b) =
      tapeLoaded (o++[b]) T (o.length+1) := by
  unfold tapeLoaded
  rw [List.take_of_length_le (by omega : o.length≤o.length),
      List.take_of_length_le (by simp : (o++[b]).length≤o.length+1),List.map_append]
  have hlen : (o.map trit).length=o.length := by simp
  rw [List.set_append_right _ _ (by omega),hlen,Nat.sub_self]
  have hh : T+1-o.length=(T-o.length)+1 := by omega
  rw [hh,List.replicate_succ]
  simp [show T+1-(o.length+1)=T-o.length by omega]

theorem push_apply (w o F : Bits) (T h s dest mi : Nat) (b : Bool)
    (hw : w.length≤T) (ho : o.length≤T) :
    applyRow .decision F (pcfg w o T h s) (pushRow dest mi b) =
      pcfg w (o++[b]) T (moveInput F.length h mi) dest := by
  simp [applyRow,pcfg,pushRow,tapes,List.range_succ,moveHead,appendAction,
    Cutoff1235.blankOverwrite w T w.length (by omega) hw]
  exact loaded_append o b T ho

theorem hold_apply (w o F : Bits) (T h s dest mi : Nat)
    (hw : w.length≤T) (ho : o.length≤T) :
    applyRow .decision F (pcfg w o T h s) (holdRow dest mi) =
      pcfg w o T (moveInput F.length h mi) dest := by
  simp [applyRow,pcfg,holdRow,tapes,List.range_succ,moveHead,appendAction,
    Cutoff1235.blankOverwrite w T w.length (by omega) hw,
    Cutoff1235.blankOverwrite o T o.length (by omega) ho]

theorem exact_step (w o F : Bits) (T h s : Nat) (hs : s<3) :
    step .decision (some prefixCode) F (pcfg w o T h s) =
      applyRow .decision F (pcfg w o T h s) (prefixRow s (inputSymbol F h)) := by
  rw [step]
  change (if s<3 then _ else _) = _
  rw [if_pos hs,pcfg_rule _ _ _ _ _ _ hs]

theorem header_bit (w o F : Bits) (T h : Nat)
    (hw : w.length≤T) (ho : o.length≤T) (hh : h≤F.length) :
    step .decision (some prefixCode) F (pcfg w o T h 0) =
      pcfg w (o++[true]) T (h+1) 0 := by
  have hsym : inputSymbol F h≠3 := by
    by_cases hz : h=0
    · simp [inputSymbol,hz]
    · rw [inputSymbol,if_neg hz,if_pos hh]
      cases F.getD (h-1) false <;> decide
  rw [exact_step _ _ _ _ _ _ (by decide : 0<3)]
  simp [prefixRow,hsym]
  rw [push_apply _ _ _ _ _ _ _ _ _ hw ho]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : h+1≤F.length+1)]

theorem header_delim (w o F : Bits) (T : Nat)
    (hw : w.length≤T) (ho : o.length≤T) :
    step .decision (some prefixCode) F (pcfg w o T (F.length+1) 0) =
      pcfg w (o++[false]) T F.length 1 := by
  rw [exact_step _ _ _ _ _ _ (by decide : 0<3)]
  have hsym : inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬ F.length+1≤F.length by omega]
  rw [hsym]
  simp [prefixRow]
  rw [push_apply _ _ _ _ _ _ _ _ _ hw ho]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : F.length≤F.length+1)]

theorem rewind_bit (w o F : Bits) (T h : Nat)
    (hw : w.length≤T) (ho : o.length≤T) (hh : h≤F.length) (hp : 0<h) :
    step .decision (some prefixCode) F (pcfg w o T h 1) =
      pcfg w o T (h-1) 1 := by
  have hsym : inputSymbol F h≠0 := by
    simp [inputSymbol,show h≠0 by omega,hh]
  rw [exact_step _ _ _ _ _ _ (by decide : 1<3)]
  simp [prefixRow,hsym]
  rw [hold_apply _ _ _ _ _ _ _ _ hw ho]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : h-1≤F.length+1)]

theorem rewind_start (w o F : Bits) (T : Nat)
    (hw : w.length≤T) (ho : o.length≤T) :
    step .decision (some prefixCode) F (pcfg w o T 0 1) =
      pcfg w o T 1 2 := by
  rw [exact_step _ _ _ _ _ _ (by decide : 1<3)]
  simp [prefixRow,inputSymbol]
  rw [hold_apply _ _ _ _ _ _ _ _ hw ho]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : 1≤F.length+1)]

theorem copy_bit (w o F : Bits) (T i : Nat)
    (hw : w.length≤T) (ho : o.length≤T) (hi : i<F.length) :
    step .decision (some prefixCode) F (pcfg w o T (i+1) 2) =
      pcfg w (o++[F.getD i false]) T (i+2) 2 := by
  have hh : i+1≤F.length := by omega
  have hsym : inputSymbol F (i+1)=trit (F.getD i false) := by
    simp [inputSymbol,hh,trit]
  rw [exact_step _ _ _ _ _ _ (by decide : 2<3),hsym]
  cases hb : F.getD i false <;>
    simp [prefixRow,trit,bitNat,moveInput,moveHead,Nat.min_eq_right (by omega : i+2≤F.length+1),
       push_apply _ _ _ _ _ _ _ _ _ hw ho]

theorem copy_marker (w o F : Bits) (T : Nat)
    (hw : w.length≤T) (ho : o.length≤T) :
    step .decision (some prefixCode) F (pcfg w o T (F.length+1) 2) =
      pcfg w (o++[true]) T (F.length+1) 3 := by
  rw [exact_step _ _ _ _ _ _ (by decide : 2<3)]
  have hsym : inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬ F.length+1≤F.length by omega]
  rw [hsym]
  simp [prefixRow]
  rw [push_apply _ _ _ _ _ _ _ _ _ hw ho]
  simp [moveInput,moveHead]

#print axioms prefixLegal
#print axioms pcfg_rule
#print axioms header_bit
#print axioms header_delim
#print axioms rewind_bit
#print axioms rewind_start
#print axioms copy_bit
#print axioms copy_marker

def advance (f : Config→Config) (c : Config) : Nat→Config
  | 0 => c
  | n+1 => f (advance f c n)

theorem advance_add (f : Config→Config) (c : Config) (n k : Nat) :
    advance f c (n+k) = advance f (advance f c n) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [advance,ih]

theorem advance_step_first (f : Config→Config) (c : Config) (n : Nat) :
    advance f (f c) n = advance f c (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [advance,ih]

theorem advance_chain (f : Config→Config) (c : Config) (n : Nat) :
    (makeChain f c n).getD n c = advance f c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,List.getD_cons_succ]
    have hk : n < (makeChain f (f c) n).length := by rw [makeChain_length]; omega
    have hh:=ih (f c)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some] at hh ⊢
    rw [hh,advance_step_first]

def nativePrefix (F : Bits) : Config→Config :=
  step .decision (some prefixCode) F

theorem header_run (w F : Bits) (T k : Nat) (hw : w.length≤T)
    (ht : F.length+1≤T) (hk : k≤F.length+1) :
    advance (nativePrefix F) (pcfg w [] T 0 0) k =
      pcfg w (List.replicate k true) T k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [advance,ih (by omega)]
    unfold nativePrefix
    rw [header_bit w _ F T k hw (by simp; omega) (by omega)]
    rw [List.replicate_succ']

theorem rewind_run (w o F : Bits) (T k : Nat) (hw : w.length≤T)
    (ho : o.length≤T) (hk : k≤F.length) :
    advance (nativePrefix F) (pcfg w o T F.length 1) k =
      pcfg w o T (F.length-k) 1 := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [advance,ih (by omega)]
    unfold nativePrefix
    rw [rewind_bit w o F T (F.length-k) hw ho (by omega) (by omega)]
    congr 1

theorem copy_run (w o F : Bits) (T k : Nat) (hw : w.length≤T)
    (ht : o.length+F.length≤T) (hk : k≤F.length) :
    advance (nativePrefix F) (pcfg w o T 1 2) k =
      pcfg w (o++F.take k) T (k+1) 2 := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [advance,ih (by omega)]
    unfold nativePrefix
    rw [copy_bit w _ F T k hw (by simp [List.length_take]; omega) (by omega)]
    rw [List.take_succ_eq_append_getElem (by omega : k<F.length)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k<F.length),List.append_assoc]

def pairStem (F : Bits) : Bits :=
  List.replicate (F.length+1) true ++ [false] ++ F ++ [true]

theorem prefix_run (w F : Bits) (T : Nat) (hw : w.length≤T)
    (ht : 2*F.length+3≤T) :
    advance (nativePrefix F) (pcfg w [] T 0 0) (3*F.length+4) =
      pcfg w (pairStem F) T (F.length+1) 3 := by
  let f:=nativePrefix F
  let o:=List.replicate (F.length+1) true
  let p:=o++[false]
  have h₁ : advance f (pcfg w [] T 0 0) (F.length+1)=
      pcfg w o T (F.length+1) 0 := header_run w F T _ hw (by omega) (by omega)
  have h₂ : f (pcfg w o T (F.length+1) 0)=pcfg w p T F.length 1 :=
    header_delim w o F T hw (by simp [o]; omega)
  have h₃ : advance f (pcfg w p T F.length 1) F.length=pcfg w p T 0 1 := by
    simpa [f] using rewind_run w p F T F.length hw (by simp [p,o]; omega) (by omega)
  have h₄ : f (pcfg w p T 0 1)=pcfg w p T 1 2 :=
    rewind_start w p F T hw (by simp [p,o]; omega)
  have h₅ : advance f (pcfg w p T 1 2) F.length=pcfg w (p++F) T (F.length+1) 2 := by
    simpa [f] using copy_run w p F T F.length hw (by simp [p,o]; omega) (by omega)
  have h₆ : f (pcfg w (p++F) T (F.length+1) 2)=pcfg w (p++F++[true]) T (F.length+1) 3 :=
    copy_marker w (p++F) F T hw (by simp [p,o]; omega)
  change advance f _ (3*F.length+4)=_
  rw [show 3*F.length+4 = (F.length+1)+1+F.length+1+F.length+1 by omega]
  rw [advance_add,advance_add,advance_add,advance_add,advance_add,h₁]
  simp only [advance]
  rw [h₂,h₃,h₄,h₅,h₆]
  rfl

theorem prefix_trajectory (w F : Bits) (T : Nat) (hw : w.length≤T)
    (ht : 2*F.length+3≤T) :
    (makeChain (nativePrefix F) (pcfg w [] T 0 0) (3*F.length+4)).getD
      (3*F.length+4) (pcfg w [] T 0 0) =
        pcfg w (pairStem F) T (F.length+1) 3 := by
  rw [advance_chain,prefix_run w F T hw ht]

#print axioms header_run
#print axioms rewind_run
#print axioms copy_run
#print axioms prefix_run
#print axioms prefix_trajectory

def smokePrefix (w F : Bits) : Bool :=
  let T:=w.length+3*F.length+8
  decide (advance (nativePrefix F) (pcfg w [] T 0 0) (3*F.length+4) =
    pcfg w (pairStem F) T (F.length+1) 3)
#eval smokePrefix [] []
#eval smokePrefix [false,true,false] []
#eval smokePrefix [] [false,true,false]
#eval smokePrefix [true,false,false] [false,false,true,false]

theorem loaded_prefix_trajectory (w F : Bits) (H : Nat)
    (hH : w.length+3*F.length+4≤H) :
    let M:=loader w prefixCode
    let I:=initial .decision (some M) H
    (makeChain (step .decision (some M) F) I H).getD
      (w.length+3*F.length+4) I =
      shiftConfig w.length (pcfg w (pairStem F) H (F.length+1) 3) := by
  let M:=loader w prefixCode
  let I:=initial .decision (some M) H
  let c:=pcfg w [] H 0 0
  have hc : {loadingConfig w H w.length with state:=0}=c := by
    simp [c,loadingConfig,pcfg,tapeLoaded,List.replicate_succ]
  have hi : Inv .decision (some prefixCode) F H w.length c := by
    rw [←hc]
    exact loaded_start_inv w prefixCode F H (by omega)
  have hload : (makeChain (step .decision (some M) F) I w.length).getD w.length I =
      shiftConfig w.length c := by
    rw [show I=loadingConfig w H 0 from initial_loading w prefixCode H prefixLegal]
    rw [loading_chain w prefixCode F H 0 w.length prefixLegal (by omega) (by omega)]
    rw [loadRowsAux_getD w H 0 w.length w.length (by omega)]
    rw [Nat.zero_add,continuation_start w H,hc]
  have hs:=makeChain_splice (step .decision (some M) F) I w.length (3*F.length+4)
  rw [hload,continuation_chain w prefixCode F c H w.length (3*F.length+4) prefixLegal hi] at hs
  change (makeChain (step .decision (some M) F) I H).getD (w.length+3*F.length+4) I=_
  rw [makeChain_getD_at _ _ _ H _ hH,
      show w.length+3*F.length+4=w.length+(3*F.length+4) by omega,hs]
  have ha : ((makeChain (step .decision (some M) F) I w.length).take w.length).length=w.length := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),ha,Nat.add_sub_cancel_left,List.getElem?_map]
  have hf : (makeChain (step .decision (some prefixCode) F) c (3*F.length+4)).getD
      (3*F.length+4) c = pcfg w (pairStem F) H (F.length+1) 3 :=
    prefix_trajectory w F H (by omega) (by omega)
  have hb : 3*F.length+4 < (makeChain (step .decision (some prefixCode) F) c (3*F.length+4)).length := by
    rw [makeChain_length]; omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some] at hf ⊢
  exact congrArg (shiftConfig w.length) hf

theorem loaded_prefix_parse (w : Bits) :
    parseMarked .decision (markedCode .decision (loader w prefixCode)) =
      some (loader w prefixCode) :=
  loader_parse _ _ prefixLegal

#print axioms loaded_prefix_trajectory
#print axioms loaded_prefix_parse

def smokeLoaded (w F : Bits) : Bool :=
  let M:=loader w prefixCode
  let t:=w.length+3*F.length+4
  let H:=t+3
  let I:=initial .decision (some M) H
  decide ((makeChain (step .decision (some M) F) I H).getD t I =
    shiftConfig w.length (pcfg w (pairStem F) H (F.length+1) 3))
#eval smokeLoaded [] []
#eval smokeLoaded [false,true,false] [false,false,true,false]

theorem pair_body_alignment (F a : Bits) :
    pairStem F ++ a =
      List.replicate (mark F).length true ++ [false] ++ mark F ++ a := by
  simp [pairStem,mark,List.append_assoc]

def withContinuation (C : Code) : Code :=
  ⟨3+C.q,prefixCode.rows++C.rows.map (shiftRow 3)⟩

theorem withContinuationLegal (C : Code) (hc : Legal .decision C) :
    Legal .decision (withContinuation C) := by
  refine ⟨by simp [withContinuation]; omega,?_,?_⟩
  · simp [withContinuation,prefixCode,hc.2.1,Nat.add_mul]
  · intro r hr
    change r∈prefixCode.rows++C.rows.map (shiftRow 3) at hr
    rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨hd,hl,hs⟩ := (rowOK_iff _ _ _).mp (prefixLegal.2.2 r hr)
      exact (rowOK_iff _ _ _).mpr ⟨by change r.dest≤3+C.q+1; change r.dest≤3+1 at hd; omega,hl,hs⟩
    · obtain ⟨r0,hr0,he⟩:=List.mem_map.mp hr
      rw [←he]
      exact shiftRow_legal C.q 3 r0 (hc.2.2 _ hr0)

theorem withContinuation_prefixStep (C : Code) (F : Bits) (c : Config)
    (hs : c.state<3) (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (withContinuation C)) F c =
      step .decision (some prefixCode) F c := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hlen : prefixCode.rows.length=3*scans .decision:=by simp [prefixCode]
  have hj : j<prefixCode.rows.length := by
    rw [hlen]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hrow : actualRule .decision (withContinuation C) F c =
      actualRule .decision prefixCode F c := by
    unfold actualRule
    change (prefixCode.rows++C.rows.map (shiftRow 3)).getD j _ = prefixCode.rows.getD j _
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
  rw [step,step]
  rw [if_pos (show c.state<(withContinuation C).q by simp [withContinuation]; omega),
      if_pos (show c.state<prefixCode.q by exact hs),hrow]

theorem withContinuation_shiftStep (C : Code) (F : Bits) (c : Config)
    (hc : Legal .decision C) (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (withContinuation C)) F (shiftConfig 3 c) =
      shiftConfig 3 (step .decision (some C) F c) := by
  by_cases hs : c.state<C.q
  · let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
    have hj : j<C.rows.length := by
      rw [hc.2.1]
      exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
    have hidx : rowIndex .decision (shiftConfig 3 c).state
      (inputSymbol F (shiftConfig 3 c).inputHead) (scannedWork .decision (shiftConfig 3 c)) =
      3*scans .decision+j := by
      simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
    have hlen : prefixCode.rows.length=3*scans .decision := by simp [prefixCode]
    have hrow : actualRule .decision (withContinuation C) F (shiftConfig 3 c) =
      shiftRow 3 (actualRule .decision C F c) := by
      unfold actualRule
      rw [hidx]
      change (prefixCode.rows++C.rows.map (shiftRow 3)).getD (3*scans .decision+j) _ = _
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen,Nat.add_sub_cancel_left]
      rw [List.getElem?_map]
      change (Option.map (shiftRow 3) C.rows[j]?).getD _ = shiftRow 3 (C.rows[j]?.getD _)
      simp [List.getElem?_eq_getElem hj]
    have hs' : (shiftConfig 3 c).state<(withContinuation C).q := by simp [shiftConfig,withContinuation,hs]
    simp only [step,hs,hs',if_pos]
    rw [hrow]
    rfl
  · have hs' : (withContinuation C).q≤(shiftConfig 3 c).state := by simp [shiftConfig,withContinuation]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

#print axioms pair_body_alignment
#print axioms withContinuationLegal
#print axioms withContinuation_prefixStep
#print axioms withContinuation_shiftStep
end Cutoff1247
