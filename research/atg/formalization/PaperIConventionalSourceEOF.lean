import PaperIConventionalSourceTags

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 900000

theorem eof_stroke_symbol (pre:Word) (j k:Nat) (hk:k<j) :
    inputSymbol (pre++List.replicate j true) (pre.length+k+1)=2 := by
  have hd:(pre++List.replicate j true).getD (pre.length+k) false=true:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp [List.getElem?_replicate,hk]
  have hp:pre.length+k+1≤(pre++List.replicate j true).length:=by simp;omega
  simp only [inputSymbol,hd,bitNat,hp,show pre.length+k+1≠0 by omega,if_true,if_false,Nat.add_sub_cancel]

theorem general_stroke_enter (F:Word) (T pos k seen:Nat) (out:Word)
    (hk:k<seen) (ha:inputSymbol F pos=2) (hp:pos+1≤F.length+1) :
    step .search (some (code sourceSpec)) F (sourceCfg T 8 pos k seen out)=
      sourceCfg T (queue 6) (pos+1) (k+1) seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD k 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD k 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv,ha]
  have he:(seenTape T seen).getD k 0=1:=by rw [seen_read,if_pos hk]
  have hsame:(seenTape T seen).set k 1=seenTape T seen:=by rw [←he,set_same]
  simp only [sourceSpec,sourceAction,he,if_pos rfl,if_true,if_false,quiet,
    show ¬(8:Nat)≥20 by decide,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,
    show (8:Nat)≠2 by decide,show (8:Nat)≠3 by decide,show (8:Nat)≠4 by decide,
    show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,show (8:Nat)≠7 by decide]
  rw [hsame,set_same]
  simp [moveHead,moveInput,Nat.min_eq_right hp,appendAction,cfg]

theorem general_stroke_cycle (F:Word) (T pos k seen:Nat) (out:Word)
    (hk:k<seen) (ha:inputSymbol F pos=2) (hp:pos+1≤F.length+1) :
    iter (step .search (some (code sourceSpec)) F) (sourceCfg T 8 pos k seen out) 4=
      sourceCfg T 8 (pos+1) (k+1) seen (out++tokenStroke) := by
  rw [show (4:Nat)=1+(emission 6).length by decide,iter_add,iter]
  change iter _ (step .search (some (code sourceSpec)) F (sourceCfg T 8 pos k seen out)) _ = _
  rw [general_stroke_enter F T pos k seen out hk ha hp,emit_run _ _ _ _ _ 6 _ (by decide) hp]
  rfl

theorem eof_stroke_prefix (pre:Word) (j k seen T:Nat) (out:Word) (hk:k≤j) (hs:k≤seen) :
    iter (step .search (some (code sourceSpec)) (pre++List.replicate j true))
      (sourceCfg T 8 (pre.length+1) 0 seen out) (4*k)=
      sourceCfg T 8 (pre.length+k+1) k seen (out++(List.replicate k tokenStroke).flatten) := by
  induction k with
  | zero=>simp [iter]
  | succ k ih=>
    rw [show 4*(k+1)=4*k+4 by omega,iter_add,ih (by omega) (by omega),
      general_stroke_cycle _ _ _ _ _ _ (by omega) (eof_stroke_symbol pre j k (by omega)) (by simp;omega)]
    simp [List.replicate_succ',List.flatten_append,List.append_assoc,Nat.add_assoc]

theorem general_bad_enter (F:Word) (T pos j seen:Nat) (out:Word)
    (hp:pos≤F.length+1)
    (ha:inputSymbol F pos=3 ∨ (inputSymbol F pos=2 ∧ seen≤j)) :
    step .search (some (code sourceSpec)) F (sourceCfg T 8 pos j seen out)=
      sourceCfg T (queue 8) pos j seen out := by
  unfold sourceCfg
  have hw:(seenTape T seen).getD j 0<3:=by rw [seen_read];split <;> decide
  have hv:(originTape T).getD j 0<3:=by rw [origin_read];split <;> decide
  rw [step_live _ _ _ _ _ _ _ _ _ _ (by decide) hw hv]
  rcases ha with ha|⟨ha,hj⟩
  · simp only [sourceSpec,sourceAction,ha,if_true,if_false,quiet,
      show ¬(8:Nat)≥20 by decide,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,
      show (8:Nat)≠2 by decide,show (8:Nat)≠3 by decide,show (8:Nat)≠4 by decide,
      show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,show (8:Nat)≠7 by decide,
      show (3:Nat)≠2 by decide,show (3:Nat)≠1 by decide]
    rw [set_same,set_same]
    simp [moveHead,moveInput,Nat.min_eq_right hp,appendAction,cfg]
  · have he:(seenTape T seen).getD j 0=0:=by rw [seen_read,if_neg (by omega)]
    have hset:(seenTape T seen).set j 0=seenTape T seen:=by rw [←he,set_same]
    simp only [sourceSpec,sourceAction,ha,he,if_true,if_false,quiet,
      show ¬(8:Nat)≥20 by decide,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,
      show (8:Nat)≠2 by decide,show (8:Nat)≠3 by decide,show (8:Nat)≠4 by decide,
      show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,show (8:Nat)≠7 by decide,
      show (0:Nat)≠1 by decide]
    rw [hset,set_same]
    simp [moveHead,moveInput,Nat.min_eq_right hp,appendAction,cfg]

theorem eof_unary_poison (pre:Word) (j seen T:Nat) (out:Word) :
    let k:=min j seen
    iter (step .search (some (code sourceSpec)) (pre++List.replicate j true))
      (sourceCfg T 8 (pre.length+1) 0 seen out) (4*k+2)=
      sourceCfg T q (pre.length+k+1) k seen
        (out++(List.replicate k tokenStroke).flatten++[false]) := by
  dsimp only
  let k:=min j seen
  have hk:k≤j:=Nat.min_le_left _ _
  have hs:k≤seen:=Nat.min_le_right _ _
  have hp:pre.length+k+1≤(pre++List.replicate j true).length+1:=by simp;omega
  have ha:inputSymbol (pre++List.replicate j true) (pre.length+k+1)=3 ∨
      (inputSymbol (pre++List.replicate j true) (pre.length+k+1)=2 ∧ seen≤k):=by
    by_cases h:k=j
    · left
      have he:pre.length+k+1=(pre++List.replicate j true).length+1:=by simp;omega
      rw [he,source_symbol_eof]
    · right
      have hh:k<j:=by omega
      exact ⟨eof_stroke_symbol pre j k hh,by dsimp [k] at *;omega⟩
  rw [iter_add _ _ (4*k) 2,eof_stroke_prefix pre j k seen T out hk hs]
  simp only [iter]
  rw [general_bad_enter _ _ _ _ _ _ hp ha,poison_run _ _ _ _ _ _ hp]

#print axioms eof_stroke_symbol
#print axioms general_stroke_enter
#print axioms general_stroke_cycle
#print axioms eof_stroke_prefix
#print axioms general_bad_enter
#print axioms eof_unary_poison
end PaperI.ConventionalSourceMachine
