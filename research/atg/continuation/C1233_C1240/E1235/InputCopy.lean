import PaperIILoader
namespace Cutoff1235
open PaperI.Native ATG.PaperII.Loader

def copyRow (i : Nat) : Row :=
  ⟨if i=3 then 1 else 0,
   [0,if i=1 ∨ i=2 then i else 0,0,0,0,
    if i=3 then 1 else 2,
    1,if i=1 ∨ i=2 then 2 else 1,1,1,1]⟩

def copyCode : Code :=
  ⟨1,(List.range (scans .decision)).map (fun j => copyRow (j/243))⟩

theorem copyLegal : Legal .decision copyCode := by
  refine ⟨by decide,by simp [copyCode],?_⟩
  intro r hr
  simp only [copyCode,List.mem_map,List.mem_range] at hr
  obtain ⟨j,hj,rfl⟩:=hr
  rw [decision_scans] at hj
  have h : j/243<4 := by omega
  have hh : j/243=0 ∨ j/243=1 ∨ j/243=2 ∨ j/243=3 := by omega
  rcases hh with hh|hh|hh|hh <;> rw [hh] <;> decide

def cpCfg (w F : Bits) (T i h state : Nat) : Config :=
  ⟨state,h,[w.length,i,0,0,0],
   [tapeLoaded w T w.length,tapeLoaded F T i,
    List.replicate (T+1) 0,List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

theorem blankAt (w : Bits) (T i : Nat) (hi : i≤w.length) :
    (tapeLoaded w T i).getD i 0=0 := by
  unfold tapeLoaded
  have hl : ((w.take i).map trit).length=i := by simp [List.length_take,Nat.min_eq_left hi]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hl,Nat.sub_self]
  cases T+1-i <;> simp

theorem blankOverwrite (w : Bits) (T i : Nat) (hi : i≤w.length) (ht : i≤T) :
    (tapeLoaded w T i).set i 0=tapeLoaded w T i := by
  unfold tapeLoaded
  have hl : ((w.take i).map trit).length=i := by simp [List.length_take,Nat.min_eq_left hi]
  rw [List.set_append_right _ _ (by omega),hl,Nat.sub_self]
  have h : T+1-i=(T-i)+1 := by omega
  rw [h,List.replicate_succ]
  rfl

theorem zeroScan (w F : Bits) (T i h st : Nat) (hi : i≤F.length) :
    scannedWork .decision (cpCfg w F T i h st) = [0,0,0,0,0] := by
  have a := blankAt w T w.length (by omega)
  have b := blankAt F T i hi
  simp [scannedWork,cpCfg,tapes,List.range_succ,List.getD_eq_getElem?_getD] at a b ⊢
  exact ⟨a,b⟩

theorem rowExact (w F : Bits) (T i h : Nat) (hi : i≤F.length) :
    actualRule .decision copyCode F (cpCfg w F T i h 0) = copyRow (inputSymbol F h) := by
  have hh := inputSymbol_bound F h
  unfold actualRule
  rw [zeroScan _ _ _ _ _ _ hi]
  simp only [rowIndex,cpCfg,Nat.zero_mul,Nat.zero_add,scanCode,List.foldl_cons,List.foldl_nil]
  have he : 3 * (3 * (3 * (3 * (3 * inputSymbol F h + 0) + 0) + 0) + 0) + 0 = inputSymbol F h * 243 := by omega
  rw [he]
  have hb : inputSymbol F h * 243 < scans .decision := by rw [decision_scans]; omega
  simp [copyCode,List.getD_eq_getElem?_getD,List.getElem?_range hb]

theorem cpStart (w F : Bits) (T : Nat) (_hw : w.length≤T) :
    step .decision (some copyCode) F (cpCfg w F T 0 0 0) = cpCfg w F T 0 1 0 := by
  rw [step]
  change (if 0<1 then applyRow .decision F _ (actualRule .decision copyCode F _) else _) = _
  rw [if_pos (by decide : 0<1)]
  rw [rowExact _ _ _ _ _ (by omega)]
  simp [inputSymbol,copyRow,applyRow,cpCfg,tapes,List.range_succ,moveInput,moveHead,appendAction,
    tapeLoaded,List.replicate_succ]

theorem cpBit (w F : Bits) (T i : Nat) (hw : w.length≤T) (hi : i<F.length) (ht : i≤T) :
    step .decision (some copyCode) F (cpCfg w F T i (i+1) 0) =
      cpCfg w F T (i+1) (i+2) 0 := by
  have hS : inputSymbol F (i+1)=trit (F.getD i false) := by
    simp [inputSymbol,show i+1≤F.length by omega,trit]
  rw [step]
  change (if 0<1 then applyRow .decision F _ (actualRule .decision copyCode F _) else _) = _
  rw [if_pos (by decide : 0<1)]
  rw [rowExact _ _ _ _ _ (by omega),hS]
  cases hb : F.getD i false <;>
    simp [copyRow,trit,bitNat,applyRow,cpCfg,tapes,List.range_succ,moveInput,moveHead,
      appendAction,blankOverwrite w T w.length (by omega) hw,Nat.min_eq_right (by omega : i+2≤F.length+1)]
  all_goals
    have h := tapeLoaded_next F T i hi ht
    rw [hb] at h
    exact h

theorem cpEnd (w F : Bits) (T : Nat) (hw : w.length≤T) (hf : F.length≤T) :
    step .decision (some copyCode) F (cpCfg w F T F.length (F.length+1) 0) =
      cpCfg w F T F.length (F.length+1) 1 := by
  rw [step]
  change (if 0<1 then applyRow .decision F _ (actualRule .decision copyCode F _) else _) = _
  rw [if_pos (by decide : 0<1)]
  rw [rowExact _ _ _ _ _ (by omega)]
  simp [inputSymbol,show ¬ F.length+1≤F.length by omega,copyRow,applyRow,cpCfg,tapes,List.range_succ,moveInput,moveHead,appendAction,
    blankOverwrite w T w.length (by omega) hw,blankOverwrite F T F.length (by omega) hf]

def prepCode (C : Code) : Code :=
  ⟨1+C.q,copyCode.rows ++ C.rows.map (shiftRow 1)⟩

theorem prepLegal (C : Code) (hc : Legal .decision C) :
    Legal .decision (prepCode C) := by
  refine ⟨by simp [prepCode]; omega,?_,?_⟩
  · simp [prepCode,copyCode,hc.2.1,Nat.add_mul]
  · intro r hr
    change r ∈ copyCode.rows ++ C.rows.map (shiftRow 1) at hr
    rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨hd,hl,hs⟩ := (rowOK_iff _ _ _).mp (copyLegal.2.2 r hr)
      exact (rowOK_iff _ _ _).mpr ⟨by change r.dest≤1+C.q+1; change r.dest≤1+1 at hd; omega,hl,hs⟩
    · obtain ⟨r0,hr0,he⟩ := List.mem_map.mp hr
      rw [←he]
      exact shiftRow_legal C.q 1 r0 (hc.2.2 _ hr0)

theorem prepStep (C : Code) (w F : Bits) (T i h : Nat) (hi : i≤F.length) :
    step .decision (some (prepCode C)) F (cpCfg w F T i h 0) =
      step .decision (some copyCode) F (cpCfg w F T i h 0) := by
  have hh := inputSymbol_bound F h
  have hb : inputSymbol F h * 243 < scans .decision := by rw [decision_scans]; omega
  have hidx : rowIndex .decision (cpCfg w F T i h 0).state
      (inputSymbol F h) (scannedWork .decision (cpCfg w F T i h 0)) = inputSymbol F h * 243 := by
    rw [zeroScan _ _ _ _ _ _ hi]
    simp [rowIndex,cpCfg,scanCode]
    omega
  have hrow : actualRule .decision (prepCode C) F (cpCfg w F T i h 0) =
      actualRule .decision copyCode F (cpCfg w F T i h 0) := by
    unfold actualRule
    change (prepCode C).rows.getD (rowIndex .decision (cpCfg w F T i h 0).state (inputSymbol F h) (scannedWork .decision (cpCfg w F T i h 0))) _ = copyCode.rows.getD (rowIndex .decision (cpCfg w F T i h 0).state (inputSymbol F h) (scannedWork .decision (cpCfg w F T i h 0))) _
    rw [hidx]
    have hlen : copyCode.rows.length=scans .decision := by simp [copyCode]
    have hlt : inputSymbol F h * 243<copyCode.rows.length := by rwa [hlen]
    simp [prepCode,List.getD_eq_getElem?_getD,List.getElem?_append_left hlt,List.getElem?_eq_getElem hlt]
  rw [step,step]
  rw [if_pos (show (cpCfg w F T i h 0).state<(prepCode C).q by change 0<1+C.q; omega),
      if_pos (show (cpCfg w F T i h 0).state<copyCode.q by change 0<1; decide),hrow]

theorem prepBits (C : Code) (w F : Bits) (T i k : Nat)
    (hw : w.length≤T) (hf : F.length≤T) (hik : i+k≤F.length) :
    (makeChain (step .decision (some (prepCode C)) F)
      (cpCfg w F T i (i+1) 0) k).getD k (cpCfg w F T i (i+1) 0) =
        cpCfg w F T (i+k) (i+k+1) 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [makeChain,List.getD_cons_succ,prepStep C w F T i (i+1) (by omega),
        cpBit w F T i hw (by omega) (by omega)]
    have hk : k < (makeChain (step .decision (some (prepCode C)) F)
      (cpCfg w F T (i+1) (i+2) 0) k).length := by rw [makeChain_length]; omega
    have he := ih (i+1) (by omega)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk] at he ⊢
    simp only [Option.getD_some] at he ⊢
    rw [he,show i+1+k=i+(k+1) by omega]

theorem prepFinished (C : Code) (w F : Bits) (T : Nat)
    (hw : w.length≤T) (hf : F.length≤T) :
    let c:=cpCfg w F T 0 0 0
    (makeChain (step .decision (some (prepCode C)) F) c (F.length+2)).getD (F.length+2) c =
      cpCfg w F T F.length (F.length+1) 1 := by
  let f:=step .decision (some (prepCode C)) F
  let c:=cpCfg w F T 0 0 0
  let c1:=cpCfg w F T 0 1 0
  let z:=cpCfg w F T F.length (F.length+1) 0
  have hstart : f c=c1 := by dsimp [f,c,c1]; rw [prepStep _ _ _ _ _ _ (by omega)]; exact cpStart w F T hw
  have hmid : (makeChain f c1 F.length).getD F.length c1=z := by
    simpa [f,c1,z] using prepBits C w F T 0 F.length hw hf (by omega)
  have hlast : f z=cpCfg w F T F.length (F.length+1) 1 := by
    dsimp [f,z]; rw [prepStep _ _ _ _ _ _ (by omega)]; exact cpEnd w F T hw hf
  change (makeChain f c (F.length+2)).getD (F.length+2) c=_
  rw [show F.length+2=(F.length+1)+1 by omega,makeChain,List.getD_cons_succ,hstart]
  have hs := makeChain_splice f c1 F.length 1
  rw [hmid] at hs
  rw [hs,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  · rw [List.length_take,makeChain_length,Nat.min_eq_left (by omega : F.length≤F.length+1)]
    simp [makeChain,hlast]
  · simp [List.length_take,makeChain_length]

#print axioms copyLegal
#print axioms cpStart
#print axioms cpBit
#print axioms cpEnd
#print axioms prepLegal
#print axioms prepStep
#print axioms prepBits
#print axioms prepFinished

theorem prepShiftRule (C : Code) (F : Bits) (c : Config)
    (hc : Legal .decision C) (hs : c.state<C.q)
    (hw : ∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (prepCode C) F (shiftConfig 1 c) =
      shiftRow 1 (actualRule .decision C F c) := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hj : j<C.rows.length := by
    rw [hc.2.1]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hrow : rowIndex .decision (shiftConfig 1 c).state
      (inputSymbol F (shiftConfig 1 c).inputHead) (scannedWork .decision (shiftConfig 1 c)) =
      scans .decision+j := by simp [shiftConfig,scannedWork,rowIndex,j,Nat.add_mul,Nat.add_assoc]
  have hcopy : copyCode.rows.length=scans .decision := by simp [copyCode]
  unfold actualRule
  rw [hrow]
  change (copyCode.rows++C.rows.map (shiftRow 1)).getD (scans .decision+j) _ = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [hcopy]; omega),hcopy,Nat.add_sub_cancel_left]
  rw [List.getElem?_map]
  change (Option.map (shiftRow 1) C.rows[j]?).getD _ = shiftRow 1 (C.rows[j]?.getD _)
  simp [List.getElem?_eq_getElem hj]

theorem prepShiftStep (C : Code) (F : Bits) (c : Config)
    (hc : Legal .decision C) (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (prepCode C)) F (shiftConfig 1 c) =
      shiftConfig 1 (step .decision (some C) F c) := by
  by_cases hs : c.state<C.q
  · have hs' : (shiftConfig 1 c).state<(prepCode C).q := by simp [shiftConfig,prepCode,hs]
    simp only [step,hs,hs',if_pos]
    rw [prepShiftRule C F c hc hs hw]
    rfl
  · have hs' : (prepCode C).q≤(shiftConfig 1 c).state := by simp [shiftConfig,prepCode]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem prepShiftChain (C : Code) (F : Bits) (c : Config) (T i n : Nat)
    (hc : Legal .decision C) (hi : Inv .decision (some C) F T i c) :
    makeChain (step .decision (some (prepCode C)) F) (shiftConfig 1 c) n =
      (makeChain (step .decision (some C) F) c n).map (shiftConfig 1) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,prepShiftStep C F c hc (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step (serialize_exact .decision C hc) hi)]

theorem compiledPrepMilestone (w F : Bits) (C : Code) (H : Nat)
    (hC : Legal .decision C) (hH : w.length+F.length+2 ≤ H) :
    let M:=loader w (prepCode C)
    let I:=initial .decision (some M) H
    (makeChain (step .decision (some M) F) I H).getD (w.length+F.length+2) I =
      shiftConfig w.length (cpCfg w F H F.length (F.length+1) 1) := by
  let K:=prepCode C
  let M:=loader w K
  let I:=initial .decision (some M) H
  let c:=cpCfg w F H 0 0 0
  have hk:=prepLegal C hC
  have hc : {loadingConfig w H w.length with state:=0}=c := by
    simp [c,loadingConfig,cpCfg,tapeLoaded,List.replicate_succ]
  have hi : Inv .decision (some K) F H w.length c := by
    rw [←hc]
    exact loaded_start_inv w K F H (by omega)
  have hload : (makeChain (step .decision (some M) F) I w.length).getD w.length I =
      shiftConfig w.length c := by
    rw [show I=loadingConfig w H 0 from initial_loading w K H hk]
    rw [loading_chain w K F H 0 w.length hk (by omega) (by omega)]
    rw [loadRowsAux_getD w H 0 w.length w.length (by omega)]
    rw [Nat.zero_add,continuation_start w H,hc]
  have hs := makeChain_splice (step .decision (some M) F) I w.length (F.length+2)
  rw [hload,continuation_chain w K F c H w.length (F.length+2) hk hi] at hs
  change (makeChain (step .decision (some M) F) I H).getD (w.length+F.length+2) I=_
  rw [makeChain_getD_at _ _ _ H _ hH,show w.length+F.length+2=w.length+(F.length+2) by omega,hs]
  have ha : ((makeChain (step .decision (some M) F) I w.length).take w.length).length=w.length := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),ha,Nat.add_sub_cancel_left,List.getElem?_map]
  have hf : (makeChain (step .decision (some K) F) c (F.length+2)).getD (F.length+2) c=cpCfg w F H F.length (F.length+1) 1 := prepFinished C w F H (by omega) (by omega)
  have hb : F.length+2 < (makeChain (step .decision (some K) F) c (F.length+2)).length := by rw [makeChain_length]; omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some] at hf ⊢
  exact congrArg (shiftConfig w.length) hf

#print axioms prepShiftRule
#print axioms prepShiftStep
#print axioms prepShiftChain
#print axioms compiledPrepMilestone

theorem compiledPrepParse (w : Bits) (C : Code) (hC : Legal .decision C) :
    parseMarked .decision (markedCode .decision (loader w (prepCode C))) =
      some (loader w (prepCode C)) :=
  loader_parse _ _ (prepLegal C hC)

def smokeCopy (w F : Bits) : Bool :=
  let C := copyCode
  let M := loader w (prepCode C)
  let t := w.length+F.length+2
  let H := t+3
  let I := initial .decision (some M) H
  let z := (makeChain (step .decision (some M) F) I H).getD t I
  decide (z=shiftConfig w.length (cpCfg w F H F.length (F.length+1) 1))

#print axioms compiledPrepParse
#eval smokeCopy [] []
#eval smokeCopy [false,true,false] []
#eval smokeCopy [] [false,true,false]
#eval smokeCopy [false,false,true,false] [true,false,false,true,false]
end Cutoff1235
