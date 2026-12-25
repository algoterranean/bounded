import PaperIConventionalSourceTags
import PaperIConventionalSourceForward

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 900000

def signQueue (o p:Bool):Nat := if o then if p then 2 else 3 else if p then 0 else 1
def closeQueue (o:Bool):Nat := if o then 5 else 4

theorem close_queue_run (pre rest:Word) (o:Bool) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++false::false::rest))
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out) (2+(emission (closeQueue o)).length)=
      sourceCfg T 1 (pre.length+3) 0 seen (out++PaperI.ConventionalDecode.closeChunk (!o)) := by
  rw [iter_add,pair_tag_run]
  have hp:pre.length+3≤(pre++false::false::rest).length+1:=by simp <;> omega
  cases o <;> simp only [closeQueue,pairState,pairMove,Bool.false_and,Bool.and_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
    rw [emit_run _ _ _ _ _ _ _ (by decide) (by simp <;> omega)] <;> rfl

theorem sign_queue_run (pre rest:Word) (o p:Bool) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++(!p)::p::rest))
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out) (2+(emission (signQueue o p)).length)=
      sourceCfg T 8 (pre.length+3) 0 seen (out++emission (signQueue o p)) := by
  rw [iter_add,pair_tag_run]
  have hp:pre.length+3≤(pre++(!p)::p::rest).length+1:=by simp <;> omega
  cases o <;> cases p <;> simp only [signQueue,pairState,pairMove,Bool.false_and,Bool.and_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true] <;>
    rw [emit_run _ _ _ _ _ _ _ (by decide) (by simp <;> omega)] <;> rfl

theorem pair_finish_run (pre:Word) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++[true,true]))
      (sourceCfg T (tagState false) (pre.length+1) 0 seen out) 3=
      sourceCfg T q (pre.length+3) 0 seen out := by
  rw [show (3:Nat)=2+1 by decide,iter_add]
  change iter _ (iter _ (sourceCfg T (tagState false) (pre.length+1) 0 seen out) 2) 1 = _
  rw [pair_tag_run pre [] true true false T seen out]
  simp only [pairState,pairMove,Bool.false_and,Bool.false_eq_true,if_false,if_true,iter]
  have h:=source_finish (pre++[true,true]) T seen out
  simpa only [List.length_append,List.length_cons,List.length_nil] using h

theorem open_finish_poison (pre rest:Word) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++true::true::rest))
      (sourceCfg T (tagState true) (pre.length+1) 0 seen out) 3=
      sourceCfg T q (pre.length+2) 0 seen (out++[false]) := by
  rw [show (3:Nat)=2+1 by decide,iter_add,pair_tag_run]
  simp only [pairState,pairMove,Bool.true_and,Bool.false_eq_true,if_false,if_true,iter]
  exact poison_run _ _ _ _ _ _ (by simp <;> omega)

theorem extra_finish_poison (pre rest:Word) (b:Bool) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++true::true::b::rest))
      (sourceCfg T (tagState false) (pre.length+1) 0 seen out) 4=
      sourceCfg T q (pre.length+3) 0 seen (out++[false]) := by
  rw [show (4:Nat)=2+2 by decide,iter_add,pair_tag_run]
  simp only [pairState,pairMove,Bool.false_and,Bool.false_eq_true,if_false,if_true,iter]
  have hf:pre++true::true::b::rest=(pre++[true,true])++b::rest:=by simp
  have hs:=source_symbol_cons (pre++[true,true]) rest b
  rw [←hf,show (pre++[true,true]).length+1=pre.length+3 by simp <;> omega] at hs
  rw [tag_step _ _ _ _ _ _ _ (by decide) (by decide),hs]
  have hp:pre.length+3≤(pre++true::true::b::rest).length+1:=by simp <;> omega
  have hm:moveInput (pre++true::true::b::rest).length (pre.length+3) 1=pre.length+3:=by simp only [moveInput,moveHead,Nat.add_sub_cancel,Nat.min_eq_right hp]
  cases b <;> change step .search (some (code sourceSpec)) _ (sourceCfg T (queue 8) (moveInput _ (pre.length+3) 1) 0 seen out)=_ <;> rw [hm] <;> exact poison_run _ _ _ _ _ _ hp

theorem single_tag_poison (pre:Word) (b o:Bool) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++[b]))
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out) 3=
      sourceCfg T q (pre.length+2) 0 seen (out++[false]) := by
  rw [show (3:Nat)=1+2 by decide,iter_add]
  simp only [iter]
  rw [first_tag_step pre [] b o T seen out]
  have hs:inputSymbol (pre++[b]) (pre.length+2)=3:=by
    have h:=source_symbol_eof (pre++[b])
    simpa only [List.length_append,List.length_cons,List.length_nil] using h
  rw [tag_step _ _ _ _ _ _ _ (by cases o <;> cases b <;> decide)
    (by cases o <;> cases b <;> decide),hs]
  have hp:pre.length+2≤(pre++[b]).length+1:=by simp
  cases o <;> cases b <;> simp [tagAction.eq_def,moveInput,moveHead,Nat.min_eq_right hp] <;>
    exact poison_run _ _ _ _ _ _ hp

#print axioms close_queue_run
#print axioms sign_queue_run
#print axioms pair_finish_run
#print axioms open_finish_poison
#print axioms extra_finish_poison
#print axioms single_tag_poison
end PaperI.ConventionalSourceMachine
