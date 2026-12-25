import PaperIConventionalSourceBad

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

def tagState (o:Bool) : Nat := if o then 2 else 1

theorem source_symbol_cons (pre rest:Word) (b:Bool) :
    inputSymbol (pre++b::rest) (pre.length+1)=if b then 2 else 1 := by
  have h:pre.length<(pre++b::rest).length:=by simp
  have hd:(pre++b::rest).getD pre.length false=b:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp
  have hp:pre.length+1≤(pre++b::rest).length:=by omega
  cases b <;> simp only [inputSymbol,hd,bitNat,show pre.length+1≠0 by omega,if_false,if_true,hp,Nat.add_sub_cancel] <;> rfl

theorem source_symbol_eof (pre:Word) :
    inputSymbol pre (pre.length+1)=3 := by
  simp [inputSymbol,show ¬pre.length+1≤pre.length by omega]

theorem first_tag_step (pre rest:Word) (b o:Bool) (T seen:Nat) (out:Word) :
    step .search (some (code sourceSpec)) (pre++b::rest)
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out)=
      sourceCfg T (if o then if b then 6 else 5 else if b then 4 else 3)
        (pre.length+2) 0 seen out := by
  rw [tag_step _ _ _ _ _ _ _ (by cases o <;> decide) (by cases o <;> decide),source_symbol_cons]
  have hp:pre.length+2≤(pre++b::rest).length+1:=by simp <;> omega
  cases b <;> cases o <;> norm_num [tagState,tagAction.eq_def,moveInput,moveHead] <;> omega

def pairState (o b c:Bool) : Nat :=
  if c then
    if b then if o then queue 8 else 7
    else if o then queue 2 else queue 0
  else if b then if o then queue 3 else queue 1
  else if o then queue 5 else queue 4

def pairMove (o b c:Bool) : Nat := if o && b && c then 1 else 2

theorem second_tag_step (pre rest:Word) (b c o:Bool) (T seen:Nat) (out:Word) :
    step .search (some (code sourceSpec)) (pre++b::c::rest)
      (sourceCfg T (if o then if b then 6 else 5 else if b then 4 else 3)
        (pre.length+2) 0 seen out)=
      sourceCfg T (pairState o b c) (pre.length+1+pairMove o b c) 0 seen out := by
  rw [tag_step _ _ _ _ _ _ _ (by cases o <;> cases b <;> decide)
    (by cases o <;> cases b <;> decide)]
  have hf:pre++b::c::rest=(pre++[b])++c::rest:=by simp
  have hpos:(pre++[b]).length+1=pre.length+2:=by simp <;> omega
  have hs:=source_symbol_cons (pre++[b]) rest c
  rw [←hf,hpos] at hs
  rw [hs]
  have hp:pre.length+3≤(pre++b::c::rest).length+1:=by simp <;> omega
  have hp':pre.length+2≤(pre++b::c::rest).length+1:=by omega
  cases b <;> cases c <;> cases o <;>
    norm_num [pairState,pairMove,tagAction.eq_def,moveInput,moveHead] <;> omega

theorem pair_tag_run (pre rest:Word) (b c o:Bool) (T seen:Nat) (out:Word) :
    iter (step .search (some (code sourceSpec)) (pre++b::c::rest))
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out) 2=
      sourceCfg T (pairState o b c) (pre.length+1+pairMove o b c) 0 seen out := by
  simp only [iter]
  rw [first_tag_step pre (c::rest) b o T seen out,second_tag_step]

theorem source_eof_tag (pre:Word) (T seen:Nat) (o:Bool) (out:Word) :
    iter (step .search (some (code sourceSpec)) pre)
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out) 2=
      sourceCfg T q (pre.length+1) 0 seen (out++[false]) := by
  simp only [iter]
  rw [tag_step _ _ _ _ _ _ _ (by cases o <;> decide) (by cases o <;> decide),source_symbol_eof]
  have hp:pre.length+1≤pre.length+1:=le_rfl
  have hm:moveInput pre.length (pre.length+1) 1=pre.length+1:=by simp [moveInput,moveHead]
  cases o <;>
    change step .search (some (code sourceSpec)) pre
      (sourceCfg T (queue 8) (moveInput pre.length (pre.length+1) 1) 0 seen out)=_ <;>
    rw [hm] <;> exact poison_run pre T _ _ _ out hp

theorem source_finish (pre:Word) (T seen:Nat) (out:Word) :
    step .search (some (code sourceSpec)) pre
      (sourceCfg T 7 (pre.length+1) 0 seen out)=sourceCfg T q (pre.length+1) 0 seen out := by
  rw [tag_step _ _ _ _ _ _ _ (by decide) (by decide),source_symbol_eof]
  norm_num [tagAction.eq_def,moveInput,moveHead]

#print axioms source_symbol_cons
#print axioms source_symbol_eof
#print axioms first_tag_step
#print axioms second_tag_step
#print axioms pair_tag_run
#print axioms source_eof_tag
#print axioms source_finish
end PaperI.ConventionalSourceMachine
