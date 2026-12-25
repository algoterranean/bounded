import PaperIConventionalSourceEmit

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 900000

def tagAction (s a:Nat) : Nat×Nat :=
  if a=1 then
    match s with
    | 1=>(3,2) | 2=>(5,2) | 3=>(queue 4,2) | 4=>(queue 1,2)
    | 5=>(queue 5,2) | 6=>(queue 3,2) | _=>(queue 8,1)
  else if a=2 then
    match s with
    | 1=>(4,2) | 2=>(6,2) | 3=>(queue 0,2) | 4=>(7,2)
    | 5=>(queue 2,2) | _=>(queue 8,1)
  else if a=3 ∧ s=7 then (q,1) else (queue 8,1)

theorem tag_action_eq (s a w v:Nat) (hs:1≤s) (ht:s≤7) (ha:a<4) :
    sourceAction s a w v=quiet (tagAction s a).1 (tagAction s a).2 w 1 v 1 := by
  interval_cases s <;> interval_cases a <;> rfl

theorem tag_step (F:Word) (T s pos j seen:Nat) (out:Word)
    (hs:1≤s) (ht:s≤7) :
    step .search (some (code sourceSpec)) F (sourceCfg T s pos j seen out)=
      sourceCfg T (tagAction s (inputSymbol F pos)).1
        (moveInput F.length pos (tagAction s (inputSymbol F pos)).2) j seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by change s<q;unfold q;omega) hw hv]
  simp only [sourceSpec,tag_action_eq _ _ _ _ hs ht (inputSymbol_bound F pos),quiet]
  rw [set_same,set_same]
  simp [moveHead,appendAction,cfg]

theorem native_start (F:Word) (T:Nat) :
    step .search (some (code sourceSpec)) F (initial .search (some (code sourceSpec)) T)=
      sourceCfg T 1 1 0 0 [] := by
  rw [initial_cfg]
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide)
    (by simp [List.getD_eq_getElem?_getD]) (by simp [List.getD_eq_getElem?_getD])]
  simp [sourceSpec,sourceAction,quiet,seenTape,originTape,sourceCfg,cfg,
    moveInput,moveHead,appendAction,List.replicate_succ, List.replicate_succ']

theorem stroke_enter (pre:Word) (j k seen T:Nat) (rest out:Word) (hk:k<j) (hs:k<seen) :
    step .search (some (code sourceSpec)) (unarySource pre j rest)
      (sourceCfg T 8 (pre.length+k+1) k seen out)=
      sourceCfg T (queue 6) (pre.length+(k+1)+1) (k+1) seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD k 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD k 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv,stroke_scan_symbol _ _ _ _ hk]
  have he:(seenTape T seen).getD k 0=1:=by rw [seen_read,if_pos hs]
  have hsame:(seenTape T seen).set k 1=seenTape T seen:=by rw [←he,set_same]
  have hm:pre.length+k+1+1≤(unarySource pre j rest).length+1:=by simp [unarySource];omega
  simp only [sourceSpec,sourceAction,he,if_pos rfl,if_true,if_false,quiet,
    show ¬(8:Nat)≥20 by decide,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,
    show (8:Nat)≠2 by decide,show (8:Nat)≠3 by decide,show (8:Nat)≠4 by decide,
    show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,show (8:Nat)≠7 by decide]
  rw [hsame,set_same]
  simp [moveHead,moveInput,Nat.min_eq_right hm,appendAction,cfg] <;> omega

theorem stroke_cycle (pre:Word) (j k seen T:Nat) (rest out:Word) (hk:k<j) (hs:k<seen) :
    iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
      (sourceCfg T 8 (pre.length+k+1) k seen out) 4=
      sourceCfg T 8 (pre.length+(k+1)+1) (k+1) seen (out++tokenStroke) := by
  rw [show (4:Nat)=1+(emission 6).length by decide,iter_add,iter]
  rw [show iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
    (sourceCfg T 8 (pre.length+k+1) k seen out) 0 =
    sourceCfg T 8 (pre.length+k+1) k seen out by rfl,stroke_enter pre j k seen T rest out hk hs]
  rw [emit_run _ _ _ _ _ 6 _ (by decide) (by simp [unarySource];omega)]
  rfl

#print axioms tag_action_eq
#print axioms tag_step
#print axioms native_start
#print axioms stroke_enter
#print axioms stroke_cycle
end PaperI.ConventionalSourceMachine
