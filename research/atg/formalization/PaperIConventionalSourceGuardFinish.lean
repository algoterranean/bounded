import PaperIConventionalSourceGuard

/-! Complete the native first-occurrence primitive: the literal terminator
extends the old prefix only when the current name equals seen, and the
physical work heads rewind to their real origin. The next input token is
left unread. -/
namespace PaperI.ConventionalSourceGuard
open PaperI.Native ATG.PaperII.PCMSearchTwin
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 1100000

theorem terminator_symbol (pre:Bits) (j:Nat) (rest:Bits) :
    inputSymbol (unarySource pre j rest) (pre.length+j+1)=1 := by
  have hn:pre.length+j<(unarySource pre j rest).length:=by simp [unarySource]
  have hd:(unarySource pre j rest).getD (pre.length+j) false=false:=by
    rw [List.getD_eq_getElem?_getD]
    unfold unarySource
    rw [List.append_assoc,List.getElem?_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem?_append_right (by simp)]
    simp
  simp only [inputSymbol,show pre.length+j+1≠0 by omega,if_false,
    show pre.length+j+1≤(unarySource pre j rest).length by omega,if_true,Nat.add_sub_cancel,hd,bitNat,Nat.zero_add]
  rfl

theorem finish_strokes (pre:Bits) (j seen T:Nat) (rest:Bits) (hj:j≤seen) (hs:seen<T+1):
    step .search (some (code guardSpec)) (unarySource pre j rest)
      (scanCfg T 0 (pre.length+j+1) j seen)=
      scanCfg T 1 (pre.length+j+2) j (if j=seen then seen+1 else seen) := by
  unfold scanCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv,terminator_symbol]
  have hm:pre.length+j+2≤(unarySource pre j rest).length+1:=by simp [unarySource];omega
  simp only [guardSpec,guardAction,if_true,if_false,show (1:Nat)≠2 by decide]
  rw [seen_install T seen j hj hs,set_same]
  simp [moveInput,moveHead,Nat.min_eq_right hm,appendAction,cfg]

theorem rewind_step (F:Bits) (T pos j seen:Nat) (hp:0<j) (hpos:pos≤F.length+1) :
    step .search (some (code guardSpec)) F (scanCfg T 1 pos j seen)=scanCfg T 1 pos (j-1) seen := by
  unfold scanCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv]
  have he:(originTape T).getD j 0=0:=by rw [origin_read,if_neg (by omega)]
  simp only [guardSpec,guardAction,show (1:Nat)≠0 by decide,if_false,he,show (0:Nat)≠2 by decide]
  have hset : (originTape T).set j 0 = originTape T := by rw [←he,set_same]
  rw [set_same,hset]
  simp [he,moveInput,moveHead,Nat.min_eq_right hpos,appendAction,cfg]

theorem rewind_to_origin (F:Bits) (T pos j seen:Nat) (hp:pos≤F.length+1):
    iter (step .search (some (code guardSpec)) F) (scanCfg T 1 pos j seen) j=scanCfg T 1 pos 0 seen := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iter_shift,rewind_step F T pos (j+1) seen (by omega) hp]
    simpa only [Nat.add_sub_cancel] using ih

theorem accept_origin (F:Bits) (T pos seen:Nat) (hp:pos≤F.length+1):
    step .search (some (code guardSpec)) F (scanCfg T 1 pos 0 seen)=scanCfg T 2 pos 0 seen := by
  unfold scanCfg
  have hw:(seenTape T seen).getD 0 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD 0 0<3:=by rw [origin_read];decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv]
  have he:(originTape T).getD 0 0=2:=by rw [origin_read];rfl
  simp only [guardSpec,guardAction,show (1:Nat)≠0 by decide,if_false,he,if_true]
  rw [←he,set_same,set_same]
  simp [moveInput,moveHead,Nat.min_eq_right hp,appendAction,cfg]

theorem guard_accept (pre:Bits) (j seen T:Nat) (rest:Bits) (hj:j≤seen) (hs:seen<T+1):
    iter (step .search (some (code guardSpec)) (unarySource pre j rest)) (scanCfg T 0 (pre.length+1) 0 seen)
      (2*j+2)=scanCfg T 2 (pre.length+j+2) 0 (if j=seen then seen+1 else seen) := by
  rw [show 2*j+2=(j+1)+j+1 by omega,iter,iter_add,
    iter,scan_prefix pre j j seen T rest le_rfl hj,finish_strokes pre j seen T rest hj hs,
    rewind_to_origin _ _ _ _ _ (by simp [unarySource];omega),accept_origin _ _ _ _ (by simp [unarySource];omega)]

#print axioms terminator_symbol
#print axioms finish_strokes
#print axioms rewind_step
#print axioms rewind_to_origin
#print axioms accept_origin
#print axioms guard_accept
end PaperI.ConventionalSourceGuard
