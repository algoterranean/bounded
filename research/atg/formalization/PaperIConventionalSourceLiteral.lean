import PaperIConventionalSourceActions

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 900000

theorem stroke_prefix (pre:Word) (j k seen T:Nat) (rest out:Word) (hk:k≤j) (hs:k≤seen) :
    iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
      (sourceCfg T 8 (pre.length+1) 0 seen out) (4*k)=
      sourceCfg T 8 (pre.length+k+1) k seen (out++(List.replicate k tokenStroke).flatten) := by
  induction k with
  | zero=>simp [iter]
  | succ k ih=>
    rw [show 4*(k+1)=4*k+4 by omega,iter_add,ih (by omega) (by omega),
      stroke_cycle pre j k seen T rest _ (by omega) (by omega)]
    simp [List.replicate_succ',List.flatten_append,List.append_assoc]

theorem end_enter (pre:Word) (j seen T:Nat) (rest out:Word) (hj:j≤seen) (hs:seen<T+1) :
    step .search (some (code sourceSpec)) (unarySource pre j rest)
      (sourceCfg T 8 (pre.length+j+1) j seen out)=
      sourceCfg T (queue 7) (pre.length+j+2) j (if j=seen then seen+1 else seen) out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv,terminator_symbol]
  have hm:pre.length+j+2≤(unarySource pre j rest).length+1:=by simp [unarySource];omega
  simp only [sourceSpec,sourceAction,if_true,if_false,quiet,
    show ¬(8:Nat)≥20 by decide,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,
    show (8:Nat)≠2 by decide,show (8:Nat)≠3 by decide,show (8:Nat)≠4 by decide,
    show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,show (8:Nat)≠7 by decide,
    show (1:Nat)≠2 by decide]
  rw [seen_install T seen j hj hs,set_same]
  simp [moveHead,moveInput,Nat.min_eq_right hm,appendAction,cfg]

theorem end_cycle (pre:Word) (j seen T:Nat) (rest out:Word) (hj:j≤seen) (hs:seen<T+1) :
    iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
      (sourceCfg T 8 (pre.length+j+1) j seen out) 4=
      sourceCfg T 9 (pre.length+j+2) j (if j=seen then seen+1 else seen) (out++tokenEnd) := by
  rw [show (4:Nat)=1+(emission 7).length by decide,iter_add,iter]
  rw [show iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
    (sourceCfg T 8 (pre.length+j+1) j seen out) 0 =
    sourceCfg T 8 (pre.length+j+1) j seen out by rfl,end_enter pre j seen T rest out hj hs]
  rw [emit_run _ _ _ _ _ 7 _ (by decide) (by simp [unarySource];omega)]
  rfl

theorem rewind_step (F:Word) (T pos j seen:Nat) (out:Word) (hj:0<j) (hp:pos≤F.length+1) :
    step .search (some (code sourceSpec)) F (sourceCfg T 9 pos j seen out)=
      sourceCfg T 9 pos (j-1) seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv]
  have he:(originTape T).getD j 0=0:=by rw [origin_read,if_neg (by omega)]
  simp only [sourceSpec,sourceAction,he,if_true,if_false,quiet,
    show ¬(9:Nat)≥20 by decide,show (9:Nat)≠0 by decide,show (9:Nat)≠1 by decide,
    show (9:Nat)≠2 by decide,show (9:Nat)≠3 by decide,show (9:Nat)≠4 by decide,
    show (9:Nat)≠5 by decide,show (9:Nat)≠6 by decide,show (9:Nat)≠7 by decide,
    show (9:Nat)≠8 by decide,show (0:Nat)≠2 by decide]
  have hset:(originTape T).set j 0=originTape T:=by rw [←he,set_same]
  rw [set_same,hset]
  simp [moveHead,moveInput,Nat.min_eq_right hp,appendAction,cfg]

theorem rewind_origin (F:Word) (T pos seen:Nat) (out:Word) (hp:pos≤F.length+1) :
    step .search (some (code sourceSpec)) F (sourceCfg T 9 pos 0 seen out)=
      sourceCfg T 2 pos 0 seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD 0 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD 0 0<3:=by rw [origin_read];decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv]
  have he:(originTape T).getD 0 0=2:=by rw [origin_read];rfl
  simp only [sourceSpec,sourceAction,he,if_true,if_false,quiet,
    show ¬(9:Nat)≥20 by decide,show (9:Nat)≠0 by decide,show (9:Nat)≠1 by decide,
    show (9:Nat)≠2 by decide,show (9:Nat)≠3 by decide,show (9:Nat)≠4 by decide,
    show (9:Nat)≠5 by decide,show (9:Nat)≠6 by decide,show (9:Nat)≠7 by decide,
    show (9:Nat)≠8 by decide]
  have hset:(originTape T).set 0 2=originTape T:=by rw [←he,set_same]
  rw [set_same,hset]
  simp [moveHead,moveInput,Nat.min_eq_right hp,appendAction,cfg]

theorem rewind_run (F:Word) (T pos j seen:Nat) (out:Word) (hp:pos≤F.length+1) :
    iter (step .search (some (code sourceSpec)) F) (sourceCfg T 9 pos j seen out) (j+1)=
      sourceCfg T 2 pos 0 seen out := by
  induction j with
  | zero=>simp only [iter];exact rewind_origin F T pos seen out hp
  | succ j ih=>
    rw [iter_shift,rewind_step F T pos (j+1) seen out (by omega) hp,Nat.add_sub_cancel]
    exact ih

theorem literal_tail (pre:Word) (j seen T:Nat) (rest out:Word) (hj:j≤seen) (hs:seen<T+1) :
    iter (step .search (some (code sourceSpec)) (unarySource pre j rest))
      (sourceCfg T 8 (pre.length+1) 0 seen out) (4*j+4+(j+1))=
      sourceCfg T 2 (pre.length+j+2) 0 (if j=seen then seen+1 else seen)
        (out++(List.replicate j tokenStroke).flatten++tokenEnd) := by
  rw [iter_add _ _ (4*j+4) (j+1),iter_add _ _ (4*j) 4,stroke_prefix pre j j seen T rest out le_rfl hj,
    end_cycle pre j seen T rest _ hj hs,rewind_run _ _ _ _ _ _ (by simp [unarySource];omega)]

#print axioms stroke_prefix
#print axioms end_enter
#print axioms end_cycle
#print axioms rewind_step
#print axioms rewind_origin
#print axioms rewind_run
#print axioms literal_tail
end PaperI.ConventionalSourceMachine
