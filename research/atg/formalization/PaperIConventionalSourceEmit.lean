import PaperIConventionalSourceMachine

namespace PaperI.ConventionalSourceMachine
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 800000

theorem emission_pos (r:Nat) : 0<(emission r).length := by
  unfold emission
  split <;> simp [tokenOpen,tokenPos,tokenNeg,tokenClose,tokenStroke,tokenEnd]

theorem emit_suffix (F:Word) (T pos j seen r:Nat) (hr:r≤8) (hp:pos≤F.length+1)
    (n:Nat) : ∀ i out, i<(emission r).length → (emission r).length-i=n →
      iter (step .search (some (code sourceSpec)) F)
        (sourceCfg T (queue r+i) pos j seen out) n=
      sourceCfg T (queueTarget r) pos j seen (out++(emission r).drop i) := by
  induction n with
  | zero=>intro i out hi hn;omega
  | succ n ih=>
    intro i out hi hn
    have hd:(emission r).drop i=(emission r)[i]::(emission r).drop (i+1):=
      List.drop_eq_getElem_cons hi
    have hb:(emission r).getD i false=(emission r)[i]:=by simp [List.getD_eq_getElem?_getD,hi]
    rw [iter_shift,emit_step F T pos j seen r i out hr hi hp,hb]
    by_cases hnext:i+1<(emission r).length
    · rw [if_pos hnext,ih (i+1) _ hnext (by omega),hd,List.append_assoc]
      rfl
    · have hn0:n=0:=by omega
      have hdrop:(emission r).drop (i+1)=[]:=List.drop_eq_nil_iff.mpr (by omega)
      subst n
      rw [if_neg hnext,iter,hd,hdrop]

theorem emit_run (F:Word) (T pos j seen r:Nat) (out:Word) (hr:r≤8) (hp:pos≤F.length+1) :
    iter (step .search (some (code sourceSpec)) F) (sourceCfg T (queue r) pos j seen out)
      (emission r).length=sourceCfg T (queueTarget r) pos j seen (out++emission r) := by
  simpa using emit_suffix F T pos j seen r hr hp (emission r).length 0 out (emission_pos r) (by omega)

theorem poison_run (F:Word) (T pos j seen:Nat) (out:Word) (hp:pos≤F.length+1) :
    step .search (some (code sourceSpec)) F (sourceCfg T (queue 8) pos j seen out)=
      sourceCfg T q pos j seen (out++[false]) := by
  simpa [emission,queueTarget,iter] using emit_run F T pos j seen 8 out (by decide) hp

#print axioms emission_pos
#print axioms emit_suffix
#print axioms emit_run
#print axioms poison_run
end PaperI.ConventionalSourceMachine
