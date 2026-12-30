import PairPrefix
namespace Cutoff1255
open PaperI.Native ATG.PaperII.Loader

def candidateTape (a : Bits) (H : Nat) : List Nat :=
  0 :: tapeLoaded a (H-1) a.length

def acfg (w o a : Bits) (H h p s : Nat) : Config :=
  ⟨s,h,[w.length,o.length,p,0,0],
   [tapeLoaded w H w.length,tapeLoaded o H o.length,candidateTape a H,
    List.replicate (H+1) 0,List.replicate (H+1) 0],[]⟩

def candSym (a : Bits) (H p : Nat) : Nat :=
  (candidateTape a H).getD p 0

theorem candidateTape_length (a : Bits) (H : Nat) (h : a.length+1≤H) :
    (candidateTape a H).length=H+1 := by
  have ht : a.length≤H-1+1 := by omega
  simp [candidateTape,tapeLoaded_length a (H-1) a.length (by omega) ht]
  omega

theorem cand_origin (a : Bits) (H : Nat) : candSym a H 0=0 := rfl

theorem cand_right (a : Bits) (H : Nat) : candSym a H (a.length+1)=0 := by
  simp [candSym,candidateTape,List.getD_eq_getElem?_getD]
  simpa [List.getD_eq_getElem?_getD] using
    Cutoff1235.blankAt a (H-1) a.length (by omega)

theorem cand_bit (a : Bits) (H i : Nat) (hi : i<a.length) :
    candSym a H (i+1)=trit (a.getD i false) := by
  simp only [candSym,candidateTape,List.getD_eq_getElem?_getD,List.getElem?_cons_succ,tapeLoaded]
  rw [List.take_of_length_le (by omega : a.length≤a.length)]
  have hl : i<(a.map trit).length := by simp; omega
  rw [List.getElem?_append_left hl,List.getElem?_map]
  rw [List.getElem?_eq_getElem hi]
  rfl

theorem cand_preserve (a : Bits) (H p : Nat) (ht : a.length+1≤H) (hp : p≤a.length+1) :
    (candidateTape a H).set p (candSym a H p)=candidateTape a H := by
  have hlt : p<(candidateTape a H).length := by rw [candidateTape_length a H ht]; omega
  simpa [candSym,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt] using
    List.set_getElem_self hlt

theorem scan_acfg (w o a : Bits) (H h p s : Nat) :
    scannedWork .decision (acfg w o a H h p s)=[0,0,candSym a H p,0,0] := by
  have ha:=Cutoff1235.blankAt w H w.length (by omega)
  have hb:=Cutoff1235.blankAt o H o.length (by omega)
  simp [scannedWork,acfg,tapes,List.range_succ,List.getD_eq_getElem?_getD,candSym] at ha hb ⊢
  exact ⟨ha,hb⟩

def candHold (dest mv t : Nat) : Row :=
  ⟨dest,[0,0,t,0,0,1,1,1,mv,1,1]⟩
def candPush (t : Nat) : Row :=
  ⟨2,[0,t,t,0,0,1,1,2,2,1,1]⟩

def candRow (s t : Nat) : Row :=
  if s=0 then candHold 1 0 t
  else if s=1 then
    if t=0 then candHold 2 2 t else candHold 1 0 t
  else if t=0 then candHold 3 1 t else candPush t

def appendCode : Code :=
  ⟨3,(List.range (3*scans .decision)).map
    (fun j => candRow (j/scans .decision) ((j%243)/9%3))⟩

theorem appendLegal : Legal .decision appendCode := by
  refine ⟨by decide,by simp [appendCode],?_⟩
  intro r hr
  simp only [appendCode,List.mem_map,List.mem_range] at hr
  obtain ⟨j,hj,rfl⟩:=hr
  rw [decision_scans] at hj ⊢
  have hs : j/972<3 := by omega
  have ht : j%243/9%3<3 := by omega
  have hss : j/972=0∨j/972=1∨j/972=2 := by omega
  have htt : j%243/9%3=0∨j%243/9%3=1∨j%243/9%3=2 := by omega
  rcases hss with ha|ha|ha <;> rcases htt with hb|hb|hb <;> rw [ha,hb] <;> decide

theorem rule_acfg (w o a F : Bits) (H h p s : Nat) (hs : s<3)
    (ht : candSym a H p<3) :
    actualRule .decision appendCode F (acfg w o a H h p s)=candRow s (candSym a H p) := by
  have hi:=inputSymbol_bound F h
  unfold actualRule
  rw [scan_acfg]
  simp only [rowIndex,acfg,scanCode,List.foldl_cons,List.foldl_nil]
  rw [decision_scans]
  have he : 3 * (3 * (3 * (3 * (3 * inputSymbol F h + 0) + 0) + candSym a H p) + 0) + 0 =
      inputSymbol F h * 243 + candSym a H p * 9 := by omega
  rw [he]
  have hb : s*972+(inputSymbol F h*243+candSym a H p*9)<3*972 := by omega
  have hdiv : (s*972+(inputSymbol F h*243+candSym a H p*9))/972=s := by omega
  have hmod : (s*972+(inputSymbol F h*243+candSym a H p*9))%243/9%3=candSym a H p := by omega
  simp [appendCode,decision_scans,List.getD_eq_getElem?_getD,List.getElem?_range hb,hdiv,hmod]

theorem actual_step (w o a F : Bits) (H h p s : Nat)
    (hs : s<3) (ht : candSym a H p<3) :
    step .decision (some appendCode) F (acfg w o a H h p s) =
      applyRow .decision F (acfg w o a H h p s) (candRow s (candSym a H p)) := by
  rw [step]
  change (if s<3 then _ else _) = _
  rw [if_pos hs,rule_acfg _ _ _ _ _ _ _ _ hs ht]

theorem hold_apply (w o a F : Bits) (H h p s dest mv : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H)
    (hp : p≤a.length+1) (hh : h≤F.length+1) :
    applyRow .decision F (acfg w o a H h p s) (candHold dest mv (candSym a H p)) =
       acfg w o a H h (moveHead p mv) dest := by
  simp [applyRow,acfg,candHold,tapes,List.range_succ,moveHead,moveInput,appendAction,
    Cutoff1235.blankOverwrite w H w.length (by omega) hw,
    Cutoff1235.blankOverwrite o H o.length (by omega) ho,
    cand_preserve a H p ha hp,Nat.min_eq_right hh]

theorem push_apply (w o a F : Bits) (H h p s : Nat) (b : Bool)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H)
    (hp : p≤a.length+1) (hh : h≤F.length+1) (hb : candSym a H p=trit b) :
    applyRow .decision F (acfg w o a H h p s) (candPush (candSym a H p)) =
       acfg w (o++[b]) a H h (p+1) 2 := by
  have hc:=cand_preserve a H p ha hp
  rw [hb] at hc
  simp [applyRow,acfg,candPush,hb,tapes,List.range_succ,moveHead,moveInput,appendAction,
    Cutoff1235.blankOverwrite w H w.length (by omega) hw,
    hc,Nat.min_eq_right hh]
  exact Cutoff1247.loaded_append o b H ho

theorem rewind_init (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1) :
    step .decision (some appendCode) F (acfg w o a H h (a.length+1) 0) =
      acfg w o a H h a.length 1 := by
  have ht : candSym a H (a.length+1)<3 := by rw [cand_right]; decide
  rw [actual_step _ _ _ _ _ _ _ _ (by decide : 0<3) ht]
  simp only [candRow,if_true]
  rw [hold_apply w o a F H h (a.length+1) 0 1 0 hw ho ha (by omega) hh]
  simp [moveHead]

theorem rewind_one (w o a F : Bits) (H h p : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1)
    (hp : 0<p) (hl : p≤a.length) :
    step .decision (some appendCode) F (acfg w o a H h p 1) =
      acfg w o a H h (p-1) 1 := by
  have ht : candSym a H p=trit (a.getD (p-1) false) := by
    calc
      _ = candSym a H ((p-1)+1) := by congr 1; omega
      _ = _ := cand_bit a H (p-1) (by omega)
  have hlt : candSym a H p<3 := by rw [ht]; exact trit_lt _
  have hn : candSym a H p≠0 := by rw [ht]; cases a.getD (p-1) false <;> decide
  rw [actual_step _ _ _ _ _ _ _ _ (by decide : 1<3) hlt]
  simp [candRow,hn]
  rw [hold_apply w o a F H h p 1 1 0 hw ho ha (by omega) hh]
  rfl

theorem rewind_origin (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1) :
    step .decision (some appendCode) F (acfg w o a H h 0 1) =
      acfg w o a H h 1 2 := by
  have ht : candSym a H 0<3 := by rw [cand_origin]; decide
  rw [actual_step _ _ _ _ _ _ _ _ (by decide : 1<3) ht]
  have hrow : candRow 1 (candSym a H 0) = candHold 2 2 (candSym a H 0) := by simp [candRow,cand_origin]
  rw [hrow,hold_apply w o a F H h 0 1 2 2 hw ho ha (by omega) hh]
  rfl

theorem copy_one (w o a F : Bits) (H h i : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1)
    (hi : i<a.length) :
    step .decision (some appendCode) F (acfg w o a H h (i+1) 2) =
      acfg w (o++[a.getD i false]) a H h (i+2) 2 := by
  have ht:=cand_bit a H i hi
  have hlt : candSym a H (i+1)<3 := by rw [ht]; exact trit_lt _
  have hn : candSym a H (i+1)≠0 := by rw [ht]; cases a.getD i false <;> decide
  rw [actual_step _ _ _ _ _ _ _ _ (by decide : 2<3) hlt]
  simp [candRow,hn,push_apply _ _ _ _ _ _ _ _ _ hw ho ha (by omega) hh ht]

theorem copy_end (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1) :
    step .decision (some appendCode) F (acfg w o a H h (a.length+1) 2) =
      acfg w o a H h (a.length+1) 3 := by
  have ht : candSym a H (a.length+1)<3 := by rw [cand_right]; decide
  rw [actual_step _ _ _ _ _ _ _ _ (by decide : 2<3) ht]
  have hrow : candRow 2 (candSym a H (a.length+1)) = candHold 3 1 (candSym a H (a.length+1)) := by simp [candRow,cand_right]
  rw [hrow,hold_apply w o a F H h (a.length+1) 2 3 1 hw ho ha (by omega) hh]
  rfl

#print axioms appendLegal
#print axioms rule_acfg
#print axioms rewind_init
#print axioms rewind_one
#print axioms rewind_origin
#print axioms copy_one
#print axioms copy_end

def nativeAppend (F : Bits) : Config→Config :=
  step .decision (some appendCode) F

theorem rewind_run (w o a F : Bits) (H h k : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1)
    (hk : k≤a.length) :
    Cutoff1247.advance (nativeAppend F) (acfg w o a H h a.length 1) k =
      acfg w o a H h (a.length-k) 1 := by
  induction k with
  | zero => simp [Cutoff1247.advance]
  | succ k ih =>
    rw [Cutoff1247.advance,ih (by omega)]
    unfold nativeAppend
    rw [rewind_one w o a F H h (a.length-k) hw ho ha hh (by omega) (by omega)]
    congr 1

theorem copy_run (w o a F : Bits) (H h k : Nat) (hw : w.length≤H)
    (ho : o.length+a.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1)
    (hk : k≤a.length) :
    Cutoff1247.advance (nativeAppend F) (acfg w o a H h 1 2) k =
      acfg w (o++a.take k) a H h (k+1) 2 := by
  induction k with
  | zero => simp [Cutoff1247.advance]
  | succ k ih =>
    rw [Cutoff1247.advance,ih (by omega)]
    unfold nativeAppend
    rw [copy_one w _ a F H h k hw (by simp [List.length_take]; omega) ha hh (by omega)]
    rw [List.take_succ_eq_append_getElem (by omega : k<a.length)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k<a.length),List.append_assoc]

theorem append_run (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length+a.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1) :
    Cutoff1247.advance (nativeAppend F) (acfg w o a H h (a.length+1) 0) (2*a.length+3) =
      acfg w (o++a) a H h (a.length+1) 3 := by
  let f:=nativeAppend F
  have h₁ : f (acfg w o a H h (a.length+1) 0)=acfg w o a H h a.length 1 :=
    rewind_init w o a F H h hw (by omega) ha hh
  have h₂ : Cutoff1247.advance f (acfg w o a H h a.length 1) a.length=acfg w o a H h 0 1 := by
    simpa [f] using rewind_run w o a F H h a.length hw (by omega) ha hh (by omega)
  have h₃ : f (acfg w o a H h 0 1)=acfg w o a H h 1 2 :=
    rewind_origin w o a F H h hw (by omega) ha hh
  have h₄ : Cutoff1247.advance f (acfg w o a H h 1 2) a.length=acfg w (o++a) a H h (a.length+1) 2 := by
    simpa [f] using copy_run w o a F H h a.length hw ho ha hh (by omega)
  have h₅ : f (acfg w (o++a) a H h (a.length+1) 2)=acfg w (o++a) a H h (a.length+1) 3 :=
    copy_end w (o++a) a F H h hw (by simp; omega) ha hh
  change Cutoff1247.advance f _ (2*a.length+3)=_
  rw [show 2*a.length+3=1+a.length+1+a.length+1 by omega]
  rw [Cutoff1247.advance_add,Cutoff1247.advance_add,Cutoff1247.advance_add,Cutoff1247.advance_add]
  simp only [Cutoff1247.advance]
  rw [h₁,h₂,h₃,h₄,h₅]

theorem append_trajectory (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length+a.length≤H) (ha : a.length+1≤H) (hh : h≤F.length+1) :
    (makeChain (nativeAppend F) (acfg w o a H h (a.length+1) 0) (2*a.length+3)).getD
      (2*a.length+3) (acfg w o a H h (a.length+1) 0)
      = acfg w (o++a) a H h (a.length+1) 3 := by
  rw [Cutoff1247.advance_chain,append_run w o a F H h hw ho ha hh]

theorem append_pair_wire (w F a : Bits) (H : Nat)
    (hw : w.length≤H) (ho : 2*F.length+3+a.length≤H) (ha : a.length+1≤H) :
    (makeChain (nativeAppend F)
      (acfg w (Cutoff1247.pairStem F) a H (F.length+1) (a.length+1) 0) (2*a.length+3)).getD
      (2*a.length+3) (acfg w (Cutoff1247.pairStem F) a H (F.length+1) (a.length+1) 0)
    = acfg w (List.replicate (mark F).length true ++ [false] ++ mark F ++ a)
      a H (F.length+1) (a.length+1) 3 := by
  rw [append_trajectory w (Cutoff1247.pairStem F) a F H (F.length+1)
    hw (by simp [Cutoff1247.pairStem]; omega) ha (by omega)]
  rw [Cutoff1247.pair_body_alignment]

theorem full_pair_marker (F a : Bits) :
    mark (Cutoff1247.pairStem F ++ a) =
      List.replicate (mark F).length true ++ [false] ++ mark F ++ a ++ [true] := by
  rw [Cutoff1247.pair_body_alignment]
  rfl

#print axioms rewind_run
#print axioms copy_run
#print axioms append_run
#print axioms append_trajectory
#print axioms append_pair_wire
#print axioms full_pair_marker

def smokeAppend (w o a F : Bits) : Bool :=
  let H:=w.length+o.length+2*a.length+10
  let h:=F.length+1
  decide ((makeChain (nativeAppend F) (acfg w o a H h (a.length+1) 0) (2*a.length+3)).getD
    (2*a.length+3) (acfg w o a H h (a.length+1) 0)=acfg w (o++a) a H h (a.length+1) 3)
#eval smokeAppend [] [] [] []
#eval smokeAppend [false,true,false] [true,false] [false,true] []
#eval smokeAppend [] [false,true,false] [true] [false,false,true]
#eval smokeAppend [true,false,false] [false,false,true,false] [false,false,true,false,true] [false,true,false]

theorem tape_all_trits (a : Bits) (H n : Nat) :
    ∀ t∈tapeLoaded a H n,t<3 := by
  intro t ht
  rw [tapeLoaded,List.mem_append] at ht
  rcases ht with ht|ht
  · obtain ⟨b,_,rfl⟩:=List.mem_map.mp ht
    exact trit_lt _
  · have he: t=0 := (List.mem_replicate.mp ht).2
    omega

theorem acfg_inv (w o a F : Bits) (H h p i : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H)
    (hh : h≤F.length+1) (hiw : w.length≤i) (hio : o.length≤i) (hip : p≤i) :
    Inv .decision (some appendCode) F H i (acfg w o a H h p 0) := by
  unfold PaperI.Native.Inv
  refine ⟨by simp [acfg,appendCode,codeQ],hh,rfl,?_,rfl,?_,by simp [acfg]⟩
  · intro x hx
    simp [acfg] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · intro xs hx
    simp [acfg] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ⟨tapeLoaded_length w H w.length (by omega) (by omega),tape_all_trits _ _ _⟩
    · exact ⟨tapeLoaded_length o H o.length (by omega) (by omega),tape_all_trits _ _ _⟩
    · refine ⟨candidateTape_length a H ha,?_⟩
      intro t ht
      simp only [candidateTape,List.mem_cons] at ht
      rcases ht with rfl|ht
      · decide
      · exact tape_all_trits _ _ _ _ ht
    · simp [List.mem_replicate]

theorem shifted_append_chain (F : Bits) (c : Config) (H i n : Nat)
    (hi : Inv .decision (some appendCode) F H i c) :
    makeChain (step .decision (some (Cutoff1247.withContinuation appendCode)) F)
      (shiftConfig 3 c) n =
      (makeChain (nativeAppend F) c n).map (shiftConfig 3) := by
  unfold nativeAppend
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,Cutoff1247.withContinuation_shiftStep appendCode F c appendLegal (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step (serialize_exact .decision appendCode appendLegal) hi)]

theorem combined_append_segment (w F a : Bits) (H i : Nat)
    (hw : w.length≤H) (ho : 2*F.length+3+a.length≤H) (ha : a.length+1≤H)
    (hiw : w.length≤i) (hio : 2*F.length+3≤i) (hia : a.length+1≤i) :
    let c:=acfg w (Cutoff1247.pairStem F) a H (F.length+1) (a.length+1) 0
    let M:=Cutoff1247.withContinuation appendCode
    (makeChain (step .decision (some M) F) (shiftConfig 3 c) (2*a.length+3)).getD
      (2*a.length+3) (shiftConfig 3 c)
    = shiftConfig 3 (acfg w (Cutoff1247.pairStem F++a) a H (F.length+1) (a.length+1) 3) := by
  let o:=Cutoff1247.pairStem F
  let c:=acfg w o a H (F.length+1) (a.length+1) 0
  have hol : o.length+a.length≤H := by simp [o,Cutoff1247.pairStem]; omega
  have hi : Inv .decision (some appendCode) F H i c :=
    acfg_inv w o a F H (F.length+1) (a.length+1) i hw (by omega) ha (by omega) hiw
      (by simp [o,Cutoff1247.pairStem]; omega) hia
  change (makeChain (step .decision (some (Cutoff1247.withContinuation appendCode)) F)
    (shiftConfig 3 c) (2*a.length+3)).getD (2*a.length+3) (shiftConfig 3 c)=_
  rw [shifted_append_chain F c H i (2*a.length+3) hi]
  have he : (makeChain (nativeAppend F) c (2*a.length+3)).getD (2*a.length+3) c =
      acfg w (o++a) a H (F.length+1) (a.length+1) 3 :=
    append_trajectory w o a F H (F.length+1) hw hol ha (by omega)
  have hb : 2*a.length+3 < (makeChain (nativeAppend F) c (2*a.length+3)).length := by rw [makeChain_length]; omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hb,Option.map_some,Option.getD_some]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some] at he
  exact congrArg (shiftConfig 3) he

#print axioms acfg_inv
#print axioms shifted_append_chain
#print axioms combined_append_segment

def appendThen (C : Code) : Code :=
  ⟨3+C.q,appendCode.rows++C.rows.map (shiftRow 3)⟩

theorem appendThenLegal (C : Code) (hc : Legal .decision C) :
    Legal .decision (appendThen C) := by
  refine ⟨by simp [appendThen]; omega,?_,?_⟩
  · simp [appendThen,appendCode,hc.2.1,Nat.add_mul]
  · intro r hr
    change r∈appendCode.rows++C.rows.map (shiftRow 3) at hr
    rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨hd,hl,hs⟩ := (rowOK_iff _ _ _).mp (appendLegal.2.2 r hr)
      exact (rowOK_iff _ _ _).mpr ⟨by change r.dest≤3+C.q+1; change r.dest≤3+1 at hd; omega,hl,hs⟩
    · obtain ⟨r0,hr0,he⟩:=List.mem_map.mp hr
      rw [←he]
      exact shiftRow_legal C.q 3 r0 (hc.2.2 _ hr0)

theorem appendThen_prefixStep (C : Code) (F : Bits) (c : Config)
    (hs : c.state<3) (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (appendThen C)) F c =
      step .decision (some appendCode) F c := by
  let j:=rowIndex .decision c.state (inputSymbol F c.inputHead) (scannedWork .decision c)
  have hlen : appendCode.rows.length=3*scans .decision:=by simp [appendCode]
  have hj : j<appendCode.rows.length := by
    rw [hlen]
    exact rowIndex_bound _ _ _ _ _ hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
  have hrow : actualRule .decision (appendThen C) F c =
      actualRule .decision appendCode F c := by
    unfold actualRule
    change (appendCode.rows++C.rows.map (shiftRow 3)).getD j _ = appendCode.rows.getD j _
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
  rw [step,step]
  rw [if_pos (show c.state<(appendThen C).q by simp [appendThen]; omega),
      if_pos (show c.state<appendCode.q by exact hs),hrow]

theorem appendThen_shiftStep (C : Code) (F : Bits) (c : Config)
    (hc : Legal .decision C) (hw : ∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (appendThen C)) F (shiftConfig 3 c) =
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
    have hlen : appendCode.rows.length=3*scans .decision := by simp [appendCode]
    have hrow : actualRule .decision (appendThen C) F (shiftConfig 3 c) =
      shiftRow 3 (actualRule .decision C F c) := by
      unfold actualRule
      rw [hidx]
      change (appendCode.rows++C.rows.map (shiftRow 3)).getD (3*scans .decision+j) _ = _
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hlen]; omega),hlen,Nat.add_sub_cancel_left]
      rw [List.getElem?_map]
      change (Option.map (shiftRow 3) C.rows[j]?).getD _ = shiftRow 3 (C.rows[j]?.getD _)
      simp [List.getElem?_eq_getElem hj]
    have hs' : (shiftConfig 3 c).state<(appendThen C).q := by simp [shiftConfig,appendThen,hs]
    simp only [step,hs,hs',if_pos]
    rw [hrow]
    rfl
  · have hs' : (appendThen C).q≤(shiftConfig 3 c).state := by simp [shiftConfig,appendThen]; omega
    rw [terminal_frozen hs',terminal_frozen (Nat.le_of_not_gt hs)]

theorem combined_parse (C : Code) (hc : Legal .decision C) :
    let M:=Cutoff1247.withContinuation (appendThen C)
    parseMarked .decision (markedCode .decision M)=some M := by
  exact serialize_exact _ _ (Cutoff1247.withContinuationLegal _ (appendThenLegal C hc))

#print axioms appendThenLegal
#print axioms appendThen_prefixStep
#print axioms appendThen_shiftStep
#print axioms combined_parse
end Cutoff1255
