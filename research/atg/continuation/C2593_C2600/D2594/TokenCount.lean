import PaidBounds
namespace D2594
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVIteration ATG.BinaryPVSelect D2586
noncomputable section
set_option maxHeartbeats 2000000

def countStep : Code 2:=.compose (chooseT
  (leT (mul three (succ (.var 0))) (.var 1)) (succ (.var 0)) (.var 0))
def countCode : Code 1:=iterCode (.compose z) countStep (.compose (len (.var 0)))
theorem countStep_exact (a j:Nat):
  evalCode countStep (stepArgs a j Fin.elim0)=if 3*(a+1)≤j then a+1 else a:=by
  let e:=stepArgs a j Fin.elim0
  change evalTerm (chooseT (leT (mul three (succ (.var 0))) (.var 1)) (succ (.var 0)) (.var 0)) e=_
  rw [chooseT_eval,D2578.leT_eval]
  change (if (if 3*(a+1)≤j then 1 else 0)=0 then a else a+1)=_
  split <;> simp_all

theorem countStage_exact (j:Nat):
  stage (.compose z) countStep Fin.elim0 j=(j-1)/3:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change evalCode countStep (stepArgs (stage (.compose z) countStep Fin.elim0 j) j Fin.elim0)=_
    rw [ih,countStep_exact]
    split <;> omega

theorem countCode_exact (x:Nat):
  evalCode countCode (fun _=>x)=(x.size-1)/3:=by
  have h:(fun _ : Fin 1=>x)=push x Fin.elim0:=by
    funext i;rw [Fin.eq_zero i];rfl
  rw [h,countCode,iter_eval]
  · exact countStage_exact x.size
  · intro c;rw [countStage_exact];change (c.size-1)/3≤c.size;omega

def rawInit : Code 2:=.compose (.app rawProducer ![.var 0,.var 1,.app countCode (fun _=>.var 0)])
theorem rawInit_exact {x:Nat}{db:List NativeERSound2537.Clause}
    (h:NativeERSound2537.parseRaw x.bits=some db)(s:Nat)(hw:2*x.size+3≤s.size):
    evalCode rawInit ![x,s]=encode s (ready (NativeERSound2537.maxVar db)
      db.length (D2570.pack (B s) (db.map D2570.clauseMask))) :=by
  obtain ⟨L,hL,hP⟩:=native_formed_initial_paid h s hw
  change evalCode rawProducer (fun j=>evalTerm (![.var 0,.var 1,.app countCode (fun _=>.var 0)] j) ![x,s])=_
  rw [eval_vec3]
  change evalCode rawProducer ![x,s,evalCode countCode (fun _=>x)]=_
  rw [countCode_exact,show (x.size-1)/3=L by omega]
  exact hP

#print axioms countCode_exact
#print axioms rawInit_exact
end
end D2594
