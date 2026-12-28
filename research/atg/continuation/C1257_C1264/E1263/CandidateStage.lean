import AppendCandidate
namespace Cutoff1263
open PaperI.Native ATG.PaperII.Loader

-- One literal state first reserves a blank cell at real tape-2
-- origin. Then literal candidate bits are written from cell one.
def stageRow (a : Bits) (s : Nat) : Row :=
  ⟨s+1,[0,0,if s=0 then 0 else trit (a.getD (s-1) false),
    0,0,1,1,1,2,1,1]⟩

def stageCode (a : Bits) (C : Code) : Code :=
  ⟨a.length+1+C.q,
    (List.range ((a.length+1)*scans .decision)).map
      (fun j => stageRow a (j/scans .decision)) ++
    C.rows.map (shiftRow (a.length+1))⟩

theorem stageRowLegal (a : Bits) (s q : Nat) (hs : s<q) :
    rowOK .decision q (stageRow a s)=true := by
  apply (rowOK_iff _ _ _).mpr
  refine ⟨by simp [stageRow]; omega,rfl,?_⟩
  intro t ht
  by_cases h : s=0
  · simp [stageRow,h] at ht
    omega
  · simp [stageRow,h] at ht
    have hh : trit (a[s-1]?.getD false)<3 := trit_lt _
    omega

theorem stageLegal (a : Bits) (C : Code) (hc : Legal .decision C) :
    Legal .decision (stageCode a C) := by
  refine ⟨by simp [stageCode]; omega,?_,?_⟩
  · simp [stageCode,hc.2.1,Nat.add_mul]
  · intro r hr
    simp only [stageCode,List.mem_append,List.mem_map,List.mem_range] at hr
    rcases hr with ⟨j,hj,rfl⟩ | ⟨r0,hr0,rfl⟩
    · apply stageRowLegal
      have hsc : 0<scans .decision := by decide
      have h : j/scans .decision<a.length+1 := (Nat.div_lt_iff_lt_mul hsc).mpr hj
      change j/scans .decision<a.length+1+C.q
      omega
    · exact shiftRow_legal C.q (a.length+1) r0 (hc.2.2 _ hr0)

theorem stageParse (a : Bits) (C : Code) (hc : Legal .decision C) :
    parseMarked .decision (markedCode .decision (stageCode a C))=some (stageCode a C) :=
  serialize_exact _ _ (stageLegal a C hc)

def stageStart (w : Bits) (H : Nat) : Config :=
  ⟨0,0,[w.length,0,0,0,0],
    [tapeLoaded w H w.length,List.replicate (H+1) 0,
      List.replicate (H+1) 0,List.replicate (H+1) 0,List.replicate (H+1) 0],[]⟩

def stageCfg (w a : Bits) (H k : Nat) : Config :=
  ⟨k+1,0,[w.length,0,k+1,0,0],
    [tapeLoaded w H w.length,List.replicate (H+1) 0,
      0::tapeLoaded a (H-1) k,List.replicate (H+1) 0,List.replicate (H+1) 0],[]⟩

theorem start_scan (w : Bits) (H : Nat) :
    scannedWork .decision (stageStart w H)=[0,0,0,0,0] := by
  have h:=Cutoff1235.blankAt w H w.length (by omega)
  simp [scannedWork,stageStart,tapes,List.range_succ,List.getD_eq_getElem?_getD] at h ⊢
  exact h

theorem cfg_scan (w a : Bits) (H k : Nat) (hk : k≤a.length) :
    scannedWork .decision (stageCfg w a H k)=[0,0,0,0,0] := by
  have h:=Cutoff1235.blankAt w H w.length (by omega)
  have ha:=Cutoff1235.blankAt a (H-1) k hk
  simp [scannedWork,stageCfg,tapes,List.range_succ,List.getD_eq_getElem?_getD] at h ha ⊢
  exact ⟨h,ha⟩

theorem staged_rule (a : Bits) (C : Code) (F : Bits) (c : Config)
    (hs : c.state<a.length+1) (hw : ∀ t∈scannedWork .decision c,t<3) :
    actualRule .decision (stageCode a C) F c=stageRow a c.state := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<(a.length+1)*scans .decision := rowIndex_bound _ _ _ _ _ hs
      (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hb : scanCode (inputSymbol F c.inputHead) (scannedWork .decision c)<scans .decision := by
    have h:=scanCode_bound (inputSymbol F c.inputHead) (scannedWork .decision c) hw
    have hl : (scannedWork .decision c).length=tapes .decision := by simp [scannedWork]
    rw [hl] at h
    have hh := Nat.mul_le_mul_right (3^(tapes .decision))
      (show inputSymbol F c.inputHead+1≤4 by have := inputSymbol_bound F c.inputHead; omega)
    exact Nat.lt_of_lt_of_le h hh
  have hd : j/scans .decision=c.state := by
    dsimp [j,rowIndex]
    rw [Nat.mul_comm c.state (scans .decision),
      Nat.mul_add_div (by decide : scans .decision>0),Nat.div_eq_of_lt hb,Nat.add_zero]
  unfold actualRule stageCode
  change (((List.range ((a.length+1)*scans .decision)).map (fun j => stageRow a (j/scans .decision)) ++
    C.rows.map (shiftRow (a.length+1))).getD j _) = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj)]
  simp [hj,hd]

theorem stage_first (w a F : Bits) (C : Code) (H : Nat) (hw : w.length≤H) (ht : 1≤H) :
    step .decision (some (stageCode a C)) F (stageStart w H)=stageCfg w a H 0 := by
  have hs : (stageStart w H).state<(stageCode a C).q := by simp [stageStart,stageCode]; omega
  have hr := staged_rule a C F (stageStart w H) (by simp [stageStart])
    (by rw [start_scan]; decide)
  rw [step,if_pos hs,hr]
  simp [stageStart,stageCfg,stageRow,applyRow,tapes,List.range_succ,moveInput,moveHead,
    appendAction,Cutoff1235.blankOverwrite w H w.length (by omega) hw,
    tapeLoaded,List.replicate_succ,show H-1+1=H by omega]

theorem stage_next (w a F : Bits) (C : Code) (H k : Nat)
    (hw : w.length≤H) (ht : a.length+1≤H) (hk : k<a.length) :
    step .decision (some (stageCode a C)) F (stageCfg w a H k)=stageCfg w a H (k+1) := by
  have hs : (stageCfg w a H k).state<(stageCode a C).q := by simp [stageCfg,stageCode]; omega
  have hr:=staged_rule a C F (stageCfg w a H k) (by simp [stageCfg]; omega)
    (by rw [cfg_scan w a H k (by omega)]; decide)
  rw [step,if_pos hs,hr]
  simp [stageCfg,stageRow,applyRow,tapes,List.range_succ,moveInput,moveHead,
    appendAction,Cutoff1235.blankOverwrite w H w.length (by omega) hw]
  exact tapeLoaded_next a (H-1) k hk (by omega)

theorem stage_run (w a F : Bits) (C : Code) (H k : Nat)
    (hw : w.length≤H) (ht : a.length+1≤H) (hk : k≤a.length) :
    Cutoff1247.advance (step .decision (some (stageCode a C)) F)
      (stageCfg w a H 0) k=stageCfg w a H k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Cutoff1247.advance,ih (by omega),stage_next w a F C H k hw ht (by omega)]

theorem stage_trajectory (w a F : Bits) (C : Code) (H : Nat)
    (hw : w.length≤H) (ht : a.length+1≤H) :
    (makeChain (step .decision (some (stageCode a C)) F) (stageStart w H)
        (a.length+1)).getD (a.length+1) (stageStart w H)
      = stageCfg w a H a.length := by
  rw [Cutoff1247.advance_chain,
      ←Cutoff1247.advance_step_first,stage_first w a F C H hw (by omega)]
  exact stage_run w a F C H a.length hw ht (by omega)

theorem stage_alignment (w a : Bits) (H : Nat) :
    stageCfg w a H a.length = Cutoff1255.acfg w [] a H 0 (a.length+1) (a.length+1) := by
  rfl

#print axioms stageLegal
#print axioms stageParse
#print axioms staged_rule
#print axioms stage_first
#print axioms stage_next
#print axioms stage_run
#print axioms stage_trajectory
#print axioms stage_alignment

theorem loaded_stage_trajectory (w a F : Bits) (C : Code) (H : Nat)
    (hc : Legal .decision C) (hH : w.length+a.length+1≤H) :
    let K:=stageCode a C
    let M:=loader w K
    let I:=initial .decision (some M) H
    (makeChain (step .decision (some M) F) I H).getD (w.length+a.length+1) I
      = shiftConfig w.length (stageCfg w a H a.length) := by
  let K:=stageCode a C
  let M:=loader w K
  let I:=initial .decision (some M) H
  let c:=stageStart w H
  have hk:=stageLegal a C hc
  have hcfg : {loadingConfig w H w.length with state:=0}=c := by
    simp [c,loadingConfig,stageStart,tapeLoaded,List.replicate_succ]
  have hi : Inv .decision (some K) F H w.length c := by
    rw [←hcfg]
    exact loaded_start_inv w K F H (by omega)
  have hload : (makeChain (step .decision (some M) F) I w.length).getD w.length I =
      shiftConfig w.length c := by
    rw [show I=loadingConfig w H 0 from initial_loading w K H hk]
    rw [loading_chain w K F H 0 w.length hk (by omega) (by omega)]
    rw [loadRowsAux_getD w H 0 w.length w.length (by omega)]
    rw [Nat.zero_add,continuation_start w H,hcfg]
  have hs:=makeChain_splice (step .decision (some M) F) I w.length (a.length+1)
  rw [hload,continuation_chain w K F c H w.length (a.length+1) hk hi] at hs
  change (makeChain (step .decision (some M) F) I H).getD (w.length+a.length+1) I=_
  rw [makeChain_getD_at _ _ _ H _ hH,
      show w.length+a.length+1=w.length+(a.length+1) by omega,hs]
  have ha : ((makeChain (step .decision (some M) F) I w.length).take w.length).length=w.length := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),ha,Nat.add_sub_cancel_left,List.getElem?_map]
  have hf : (makeChain (step .decision (some K) F) c (a.length+1)).getD
      (a.length+1) c = stageCfg w a H a.length :=
    stage_trajectory w a F C H (by omega) (by omega)
  have hb : a.length+1 < (makeChain (step .decision (some K) F) c (a.length+1)).length := by
    rw [makeChain_length]; omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some] at hf ⊢
  exact congrArg (shiftConfig w.length) hf

theorem loaded_stage_parse (w a : Bits) (C : Code) (hc : Legal .decision C) :
    parseMarked .decision (markedCode .decision (loader w (stageCode a C))) =
      some (loader w (stageCode a C)) :=
  loader_parse _ _ (stageLegal a C hc)

-- Transport the continuation's actual rule and step after the literal
-- candidate staging prefix (state a.length+1 is its live entry).
theorem stage_shiftStep (a : Bits) (C : Code) (F : Bits) (c : Config)
    (hc : Legal .decision C) (hw : ∀ t∈scannedWork .decision c,t<3) :
    step .decision (some (stageCode a C)) F (shiftConfig (a.length+1) c) =
      shiftConfig (a.length+1) (step .decision (some C) F c) := by
  by_cases hs : c.state<C.q
  · let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
    have hj : j<C.rows.length := by
      rw [hc.2.1]
      exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
    have hidx : rowIndex .decision (shiftConfig (a.length+1) c).state
      (inputSymbol F (shiftConfig (a.length+1) c).inputHead)
      (scannedWork .decision (shiftConfig (a.length+1) c)) =
      (a.length+1)*scans .decision+j := by
      simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
    have hlen : ((List.range ((a.length+1)*scans .decision)).map
      (fun j=>stageRow a (j/scans .decision))).length=(a.length+1)*scans .decision := by simp
    have hrow : actualRule .decision (stageCode a C) F (shiftConfig (a.length+1) c) =
      shiftRow (a.length+1) (actualRule .decision C F c) := by
      unfold actualRule
      rw [hidx]
      change (((List.range ((a.length+1)*scans .decision)).map
        (fun j=>stageRow a (j/scans .decision)))++C.rows.map (shiftRow (a.length+1))).getD
        ((a.length+1)*scans .decision+j) _ = _
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen,Nat.add_sub_cancel_left]
      rw [List.getElem?_map]
      change (Option.map (shiftRow (a.length+1)) C.rows[j]?).getD _ = shiftRow (a.length+1) (C.rows[j]?.getD _)
      simp [List.getElem?_eq_getElem hj]
    have hs' : (shiftConfig (a.length+1) c).state<(stageCode a C).q := by simp [shiftConfig,stageCode,hs]
    simp only [step,hs,hs',if_pos]
    rw [hrow]
    rfl
  · have hs' : (stageCode a C).q≤(shiftConfig (a.length+1) c).state := by simp [shiftConfig,stageCode]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

#print axioms loaded_stage_trajectory
#print axioms loaded_stage_parse
#print axioms stage_shiftStep

def smokeStage (w a F : Bits) : Bool :=
  let C:=Cutoff1247.prefixCode
  let M:=loader w (stageCode a C)
  let t:=w.length+a.length+1
  let H:=t+3
  let I:=initial .decision (some M) H
  decide ((makeChain (step .decision (some M) F) I H).getD t I =
    shiftConfig w.length (stageCfg w a H a.length))
#eval smokeStage [] [] []
#eval smokeStage [false,true,false] [false,true] []
#eval smokeStage [true,false] [false,false,true,false,true] [false,true,false]
#eval smokeStage [] [true] [false,false]
end Cutoff1263
