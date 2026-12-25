import PaperIConventionalSourceLiteral

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 800000

theorem jump_enter (pre:Word) (j seen T:Nat) (rest out:Word) (h:seen<j) :
    step .search (some (code sourceSpec)) (unarySource pre j rest)
      (sourceCfg T 8 (pre.length+seen+1) seen seen out)=
      sourceCfg T (queue 8) (pre.length+seen+1) seen seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD seen 0=0:=by rw [seen_read,if_neg (Nat.lt_irrefl _)]
  have hv:(originTape T).getD seen 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) (by rw [hw];decide) hv,
    stroke_scan_symbol _ _ _ _ h]
  have hsame:(seenTape T seen).set seen 0=seenTape T seen:=by rw [←hw,set_same]
  have hm:pre.length+seen+1≤(unarySource pre j rest).length+1:=by simp [unarySource];omega
  simp only [sourceSpec,sourceAction,hw,if_true,if_false,quiet,
    show ¬(8:Nat)≥20 by decide,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,
    show (8:Nat)≠2 by decide,show (8:Nat)≠3 by decide,show (8:Nat)≠4 by decide,
    show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,show (8:Nat)≠7 by decide,
    show (0:Nat)≠1 by decide]
  rw [hsame,set_same]
  simp [moveHead,moveInput,Nat.min_eq_right hm,appendAction,cfg]

theorem jump_poison (pre:Word) (j seen T:Nat) (rest out:Word) (h:seen<j) :
    iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
      (sourceCfg T 8 (pre.length+1) 0 seen out) (4*seen+2)=
      sourceCfg T q (pre.length+seen+1) seen seen
        (out++(List.replicate seen tokenStroke).flatten++[false]) := by
  rw [iter_add _ _ (4*seen) 2,stroke_prefix pre j seen seen T rest out (by omega) le_rfl]
  simp only [iter]
  rw [jump_enter pre j seen T rest _ h,
    poison_run _ _ _ _ _ _ (by simp [unarySource];omega)]

theorem jump_poison_mod (pre:Word) (j seen T:Nat) (rest out:Word) (h:seen<j) (ho:out.length%3=0) :
    ((iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
      (sourceCfg T 8 (pre.length+1) 0 seen out) (4*seen+2)).output).length%3=1 := by
  rw [jump_poison pre j seen T rest out h]
  have hlen:((List.replicate seen tokenStroke).flatten).length=3*seen:=by
    induction seen with
    | zero=>rfl
    | succ n ih=>simp [List.replicate_succ,List.flatten_cons,tokenStroke,ih];omega
  simp [sourceCfg,cfg,hlen]
  omega

#print axioms jump_enter
#print axioms jump_poison
#print axioms jump_poison_mod
end PaperI.ConventionalSourceMachine
