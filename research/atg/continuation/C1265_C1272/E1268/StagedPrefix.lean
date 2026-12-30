import CandidateStage

namespace Cutoff1268
open PaperI.Native ATG.PaperII.Loader
open Cutoff1255

-- Staged frame preserved at actual right blank while E1247 writes stem.
def prep (w o a : Bits) (H h s : Nat) : Config :=
  acfg w o a H h (a.length+1) s

def Mpair : Code := Cutoff1247.withContinuation appendCode
def pairStep (F : Bits) : Config→Config := step .decision (some Mpair) F

theorem prep_scan (w o a : Bits) (H h s : Nat) :
    scannedWork .decision (prep w o a H h s) = [0,0,0,0,0] := by
  unfold prep
  rw [scan_acfg,cand_right]

theorem prep_rule (w o a F : Bits) (H h s : Nat) (hs : s<3) :
    actualRule .decision Cutoff1247.prefixCode F (prep w o a H h s)
      = Cutoff1247.prefixRow s (inputSymbol F h) := by
  have hsame : actualRule .decision Cutoff1247.prefixCode F (prep w o a H h s) =
      actualRule .decision Cutoff1247.prefixCode F (Cutoff1247.pcfg w o H h s) := by
    unfold actualRule
    rw [prep_scan,Cutoff1247.pcfg_scan]
    rfl
  rw [hsame]
  exact Cutoff1247.pcfg_rule w o F H h s hs

theorem prep_step (w o a F : Bits) (H h s : Nat) (hs : s<3) :
    pairStep F (prep w o a H h s) =
      applyRow .decision F (prep w o a H h s) (Cutoff1247.prefixRow s (inputSymbol F h)) := by
  unfold pairStep Mpair
  rw [Cutoff1247.withContinuation_prefixStep appendCode F _ hs (by rw [prep_scan]; decide)]
  rw [step]
  change (if s<3 then _ else _) = _
  rw [if_pos hs,prep_rule _ _ _ _ _ _ _ hs]

theorem prep_push (w o a F : Bits) (H h s dest mi : Nat) (b : Bool)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) :
    applyRow .decision F (prep w o a H h s) (Cutoff1247.pushRow dest mi b) =
      prep w (o++[b]) a H (moveInput F.length h mi) dest := by
  have hc:=cand_preserve a H (a.length+1) ha (by omega)
  rw [cand_right] at hc
  simp [applyRow,prep,acfg,Cutoff1247.pushRow,tapes,List.range_succ,moveHead,appendAction,
    Cutoff1235.blankOverwrite w H w.length (by omega) hw,hc]
  exact Cutoff1247.loaded_append o b H ho

theorem prep_hold (w o a F : Bits) (H h s dest mi : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) :
    applyRow .decision F (prep w o a H h s) (Cutoff1247.holdRow dest mi) =
      prep w o a H (moveInput F.length h mi) dest := by
  have hc:=cand_preserve a H (a.length+1) ha (by omega)
  rw [cand_right] at hc
  simp [applyRow,prep,acfg,Cutoff1247.holdRow,tapes,List.range_succ,moveHead,appendAction,
    Cutoff1235.blankOverwrite w H w.length (by omega) hw,
    Cutoff1235.blankOverwrite o H o.length (by omega) ho,hc]

theorem header_bit (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hh : h≤F.length) :
    pairStep F (prep w o a H h 0) = prep w (o++[true]) a H (h+1) 0 := by
  have hsym : inputSymbol F h≠3 := by
    by_cases hz : h=0
    · simp [inputSymbol,hz]
    · rw [inputSymbol,if_neg hz,if_pos hh]
      cases F.getD (h-1) false <;> decide
  rw [prep_step _ _ _ _ _ _ _ (by decide : 0<3)]
  simp [Cutoff1247.prefixRow,hsym]
  rw [prep_push _ _ _ _ _ _ _ _ _ _ hw ho ha]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : h+1≤F.length+1)]

theorem header_delim (w o a F : Bits) (H : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) :
    pairStep F (prep w o a H (F.length+1) 0) = prep w (o++[false]) a H F.length 1 := by
  rw [prep_step _ _ _ _ _ _ _ (by decide : 0<3)]
  have hsym : inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬ F.length+1≤F.length by omega]
  rw [hsym]
  simp [Cutoff1247.prefixRow]
  rw [prep_push _ _ _ _ _ _ _ _ _ _ hw ho ha]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : F.length≤F.length+1)]

theorem rewind_bit (w o a F : Bits) (H h : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H)
    (hh : h≤F.length) (hp : 0<h) :
    pairStep F (prep w o a H h 1) = prep w o a H (h-1) 1 := by
  have hsym : inputSymbol F h≠0 := by simp [inputSymbol,show h≠0 by omega,hh]
  rw [prep_step _ _ _ _ _ _ _ (by decide : 1<3)]
  simp [Cutoff1247.prefixRow,hsym]
  rw [prep_hold _ _ _ _ _ _ _ _ _ hw ho ha]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : h-1≤F.length+1)]

theorem rewind_start (w o a F : Bits) (H : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) :
    pairStep F (prep w o a H 0 1) = prep w o a H 1 2 := by
  rw [prep_step _ _ _ _ _ _ _ (by decide : 1<3)]
  simp [Cutoff1247.prefixRow,inputSymbol]
  rw [prep_hold _ _ _ _ _ _ _ _ _ hw ho ha]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : 1≤F.length+1)]

theorem copy_bit (w o a F : Bits) (H i : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hi : i<F.length) :
    pairStep F (prep w o a H (i+1) 2) = prep w (o++[F.getD i false]) a H (i+2) 2 := by
  have hh : i+1≤F.length := by omega
  have hsym : inputSymbol F (i+1)=trit (F.getD i false) := by
    simp [inputSymbol,hh,trit]
  rw [prep_step _ _ _ _ _ _ _ (by decide : 2<3),hsym]
  cases hb : F.getD i false <;>
    simp [Cutoff1247.prefixRow,trit,bitNat,moveInput,moveHead,Nat.min_eq_right (by omega : i+2≤F.length+1),
      prep_push _ _ _ _ _ _ _ _ _ _ hw ho ha]

theorem copy_marker (w o a F : Bits) (H : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) :
    pairStep F (prep w o a H (F.length+1) 2) = prep w (o++[true]) a H (F.length+1) 3 := by
  rw [prep_step _ _ _ _ _ _ _ (by decide : 2<3)]
  have hsym : inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬ F.length+1≤F.length by omega]
  rw [hsym]
  simp [Cutoff1247.prefixRow]
  rw [prep_push _ _ _ _ _ _ _ _ _ _ hw ho ha]
  simp [moveInput,moveHead]

open Cutoff1247 (advance advance_add advance_chain)
theorem staged_header_run (w a F : Bits) (H k : Nat)
    (hw : w.length≤H) (ha : a.length+1≤H) (ht : F.length+1≤H) (hk : k≤F.length+1) :
    advance (pairStep F) (prep w [] a H 0 0) k =
      prep w (List.replicate k true) a H k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [advance,ih (by omega)]
    rw [header_bit w _ a F H k hw (by simp; omega) ha (by omega)]
    rw [List.replicate_succ']

theorem staged_rewind_run (w o a F : Bits) (H k : Nat)
    (hw : w.length≤H) (ho : o.length≤H) (ha : a.length+1≤H) (hk : k≤F.length) :
    advance (pairStep F) (prep w o a H F.length 1) k =
      prep w o a H (F.length-k) 1 := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [advance,ih (by omega)]
    rw [rewind_bit w o a F H (F.length-k) hw ho ha (by omega) (by omega)]
    congr 1

theorem staged_copy_run (w o a F : Bits) (H k : Nat)
    (hw : w.length≤H) (ha : a.length+1≤H) (ht : o.length+F.length≤H) (hk : k≤F.length) :
    advance (pairStep F) (prep w o a H 1 2) k =
      prep w (o++F.take k) a H (k+1) 2 := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [advance,ih (by omega)]
    rw [copy_bit w _ a F H k hw (by simp [List.length_take]; omega) ha (by omega)]
    rw [List.take_succ_eq_append_getElem (by omega : k<F.length)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : k<F.length),List.append_assoc]

theorem staged_prefix_run (w a F : Bits) (H : Nat)
    (hw : w.length≤H) (ha : a.length+1≤H) (ht : 2*F.length+3≤H) :
    advance (pairStep F) (prep w [] a H 0 0) (3*F.length+4) =
      prep w (Cutoff1247.pairStem F) a H (F.length+1) 3 := by
  let f:=pairStep F
  let o:=List.replicate (F.length+1) true
  let p:=o++[false]
  have h₁ : advance f (prep w [] a H 0 0) (F.length+1)=
      prep w o a H (F.length+1) 0 := staged_header_run w a F H _ hw ha (by omega) (by omega)
  have h₂ : f (prep w o a H (F.length+1) 0)=prep w p a H F.length 1 :=
    header_delim w o a F H hw (by simp [o]; omega) ha
  have h₃ : advance f (prep w p a H F.length 1) F.length=prep w p a H 0 1 := by
    simpa [f] using staged_rewind_run w p a F H F.length hw (by simp [p,o]; omega) ha (by omega)
  have h₄ : f (prep w p a H 0 1)=prep w p a H 1 2 :=
    rewind_start w p a F H hw (by simp [p,o]; omega) ha
  have h₅ : advance f (prep w p a H 1 2) F.length=prep w (p++F) a H (F.length+1) 2 := by
    simpa [f] using staged_copy_run w p a F H F.length hw ha (by simp [p,o]; omega) (by omega)
  have h₆ : f (prep w (p++F) a H (F.length+1) 2)=prep w (p++F++[true]) a H (F.length+1) 3 :=
    copy_marker w (p++F) a F H hw (by simp [p,o]; omega) ha
  change advance f _ (3*F.length+4)=_
  rw [show 3*F.length+4=(F.length+1)+1+F.length+1+F.length+1 by omega]
  rw [advance_add,advance_add,advance_add,advance_add,advance_add,h₁]
  simp only [advance]
  rw [h₂,h₃,h₄,h₅,h₆]
  rfl

theorem staged_full_run (w a F : Bits) (H : Nat)
    (hw : w.length≤H) (ha : a.length+1≤H) (ht : 2*F.length+3+a.length≤H) :
    advance (pairStep F) (prep w [] a H 0 0) (3*F.length+4+(2*a.length+3)) =
      prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6 := by
  rw [advance_add,staged_prefix_run w a F H hw ha (by omega)]
  let i:=w.length+a.length+3*F.length+5
  have hh:=combined_append_segment w F a H i hw ht ha (by dsimp [i]; omega)
    (by dsimp [i]; omega) (by dsimp [i]; omega)
  change (makeChain (pairStep F) (prep w (Cutoff1247.pairStem F) a H (F.length+1) 3) (2*a.length+3)).getD
    (2*a.length+3) (prep w (Cutoff1247.pairStem F) a H (F.length+1) 3) =
    prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6 at hh
  rw [advance_chain] at hh
  exact hh

theorem staged_full_trajectory (w a F : Bits) (H : Nat)
    (hw : w.length≤H) (ha : a.length+1≤H) (ht : 2*F.length+3+a.length≤H) :
    (makeChain (pairStep F) (prep w [] a H 0 0)
      (3*F.length+4+(2*a.length+3))).getD
      (3*F.length+4+(2*a.length+3)) (prep w [] a H 0 0) =
      prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6 := by
  rw [advance_chain,staged_full_run w a F H hw ha ht]

#print axioms prep_scan
#print axioms prep_step
#print axioms prep_push
#print axioms prep_hold
#print axioms staged_header_run
#print axioms staged_rewind_run
#print axioms staged_copy_run
#print axioms staged_prefix_run
#print axioms staged_full_run
#print axioms staged_full_trajectory

def smoke (w a F : Bits) : Bool :=
  let H:=w.length+3*F.length+3*a.length+10
  decide (advance (pairStep F) (prep w [] a H 0 0) (3*F.length+4+(2*a.length+3)) =
    prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6)
#eval smoke [] [] []
#eval smoke [false,true,false] [false,true] []
#eval smoke [true,false] [false,false,true,false,true] [false,true,false]
#eval smoke [] [true] [false,false]

open Cutoff1263

theorem MpairLegal : Legal .decision Mpair :=
  Cutoff1247.withContinuationLegal appendCode appendLegal

theorem pair_start_inv (w a F : Bits) (H i : Nat)
    (hw : w.length≤H) (ha : a.length+1≤H) (hiw : w.length≤i) (hia : a.length+1≤i) :
    Inv .decision (some Mpair) F H i (prep w [] a H 0 0) := by
  have hi:=acfg_inv w [] a F H 0 (a.length+1) i hw (by simp) ha (by omega) hiw (by simp) hia
  unfold PaperI.Native.Inv at hi ⊢
  exact ⟨by simp [prep,acfg,Mpair,Cutoff1247.withContinuation,appendCode,codeQ],hi.2⟩

theorem stage_shiftChain (a : Bits) (C : Code) (F : Bits) (c : Config) (H i n : Nat)
    (hc : Legal .decision C) (hi : Inv .decision (some C) F H i c) :
    makeChain (step .decision (some (stageCode a C)) F) (shiftConfig (a.length+1) c) n =
      (makeChain (step .decision (some C) F) c n).map (shiftConfig (a.length+1)) := by
  induction n generalizing c i with
  | zero => rfl
  | succ n ih =>
    rw [makeChain,makeChain,List.map_cons,stage_shiftStep a C F c hc (inv_scanned hi)]
    rw [ih _ (i+1) (inv_step (serialize_exact .decision C hc) hi)]

theorem shift_stage_inv (a : Bits) (C : Code) (F : Bits) (c : Config) (H i : Nat)
    (hi : Inv .decision (some C) F H i c) :
    Inv .decision (some (stageCode a C)) F H i (shiftConfig (a.length+1) c) := by
  unfold PaperI.Native.Inv at hi ⊢
  refine ⟨?_,?_⟩
  · simp [shiftConfig,stageCode,codeQ]
    have hs:=hi.1
    simp [codeQ] at hs
    omega
  · exact hi.2

theorem full_initial_pair (w a F : Bits) (H : Nat)
    (hH : w.length+3*a.length+3*F.length+8≤H) :
    let K:=stageCode a Mpair
    let M:=loader w K
    let I:=initial .decision (some M) H
    let total:=w.length+3*a.length+3*F.length+8
    (makeChain (step .decision (some M) F) I H).getD total I =
      shiftConfig w.length (shiftConfig (a.length+1)
        (prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6)) := by
  let K:=stageCode a Mpair
  let M:=loader w K
  let I:=initial .decision (some M) H
  let c:=prep w [] a H 0 0
  let cs:=shiftConfig (a.length+1) c
  let t0:=w.length+a.length+1
  let t1:=3*F.length+4+(2*a.length+3)
  let goal:=prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6
  have ht : w.length+3*a.length+3*F.length+8=t0+t1 := by dsimp [t0,t1]; omega
  have hc : Inv .decision (some Mpair) F H t0 c :=
    pair_start_inv w a F H t0 (by omega) (by omega) (by dsimp [t0]; omega) (by dsimp [t0]; omega)
  have hcs : Inv .decision (some K) F H t0 cs :=
    shift_stage_inv a Mpair F c H t0 hc
  have hstage : (makeChain (step .decision (some M) F) I H).getD t0 I =
      shiftConfig w.length cs := by
    have h:=loaded_stage_trajectory w a F Mpair H MpairLegal (by omega)
    exact h
  have hstage' : (makeChain (step .decision (some M) F) I t0).getD t0 I =
      shiftConfig w.length cs := by
    rw [←makeChain_getD_at _ _ _ H _ (by dsimp [t0]; omega)]
    exact hstage
  have hsplice:=makeChain_splice (step .decision (some M) F) I t0 t1
  rw [hstage',continuation_chain w K F cs H t0 t1 (stageLegal a Mpair MpairLegal) hcs] at hsplice
  rw [stage_shiftChain a Mpair F c H t0 t1 MpairLegal hc] at hsplice
  change (makeChain (step .decision (some M) F) I H).getD (w.length+3*a.length+3*F.length+8) I=_
  rw [ht,makeChain_getD_at _ _ _ H _ (by dsimp [t0,t1]; omega),hsplice]
  have hl : ((makeChain (step .decision (some M) F) I t0).take t0).length=t0 := by
    simp [List.length_take,makeChain_length]
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left]
  repeat rw [List.getElem?_map]
  have hh : (makeChain (pairStep F) c t1).getD t1 c=goal :=
    staged_full_trajectory w a F H (by omega) (by omega) (by omega)
  have hb : t1<(makeChain (pairStep F) c t1).length := by rw [makeChain_length]; omega
  change (Option.map (shiftConfig w.length) (Option.map (shiftConfig (a.length+1))
    (makeChain (pairStep F) c t1)[t1]?)).getD I = _
  rw [List.getElem?_eq_getElem hb,Option.map_some,Option.map_some,Option.getD_some]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some] at hh
  exact congrArg (fun x=>shiftConfig w.length (shiftConfig (a.length+1) x)) hh

theorem full_pair_parse (w a : Bits) :
    let M:=loader w (stageCode a Mpair)
    parseMarked .decision (markedCode .decision M)=some M :=
  loader_parse _ _ (stageLegal a Mpair MpairLegal)

#print axioms pair_start_inv
#print axioms stage_shiftChain
#print axioms shift_stage_inv
#print axioms full_initial_pair
#print axioms full_pair_parse

def smokeInitial (w a F : Bits) : Bool :=
  let M:=loader w (stageCode a Mpair)
  let t:=w.length+3*a.length+3*F.length+8
  let H:=t+3
  let I:=initial .decision (some M) H
  decide ((makeChain (step .decision (some M) F) I H).getD t I =
    shiftConfig w.length (shiftConfig (a.length+1)
      (prep w (Cutoff1247.pairStem F++a) a H (F.length+1) 6)))
#eval smokeInitial [] [] []
#eval smokeInitial [false,true,false] [false,true] []
#eval smokeInitial [true,false] [false,false,true,false,true] [false,true,false]
#eval smokeInitial [] [true] [false,false]
end Cutoff1268
