import PaidClockBody2470

namespace ATG.PaperII.PaidClock2470
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PNP.TM PNP.Complexity PNP.Strings
open CanonicalClockNative (U)
open ATG.PaperII.NativePaidClock2462
noncomputable section
set_option maxHeartbeats 500000

def taggedWith (f:Word→Bool)(next:Word→Word)(w:Word):Word:=
  [f w]++(if f w then w else next w)
theorem taggedWith_rep (f:Word→Bool)(next:Word→Word)(hf:BRep f)(hn:WRep next):WRep (taggedWith f next):=
  ProducerClockFields.append_rep (fun w=>[f w]) (fun w=>if f w then w else next w)
    (PCMBoolWordFull.boolWord f hf)
    (PCMConditionalWord.ifWord_rep _ _ _ hf PCMIdentity.identity_rep hn)

theorem body_run_with {n:Nat}(M:TM n)(f:Word→Bool)(next:Word→Word)(time:Nat→Nat)
    (hm:CleanComputesWithin M (taggedWith f next) time)
    (w:Word):
    ∃ k,k≤time w.length+1 ∧
      let c:=steps (body M) (initConfig (body M) w) k
      c.state=.halted (decision (f w)) ∧
      Tape.TapeEquiv c.tape (initTape (if f w then w else next w)) := by
  obtain ⟨k,hk,t,hr,he⟩:=hm w
  let w' := if f w then w else next w
  have he' : Tape.TapeEquiv t (initTape (f w::w')):=he
  have hphys:=steps_TapeEquiv dispatch (.running dispatch.start) he' 1
  have hcan:=dispatch_run (f w) w'
  let c:=steps dispatch ⟨.running dispatch.start,t⟩ 1
  have hstate:c.state=.halted (decision (f w)):=hphys.1.trans hcan.1
  have htape:Tape.TapeEquiv c.tape (initTape w'):=hphys.2.trans hcan.2
  have heq:c=⟨.halted (decision (f w)),c.tape⟩:=config_state_eq c _ hstate
  obtain ⟨u,hu,hlink⟩:=seq_bounded_runs M dispatch _ _ _ k 1 (decision (f w)) hr heq
  exact ⟨u,by omega,by dsimp only [body,initConfig]; rw [hlink];exact ⟨rfl,htape⟩⟩


/-- The generic paid loop accepts a native-represented transition and
semantic clock-state family. It retains arbitrary extra context by
choosing the family with an extra field. -/
def loopBudget (time:Nat→Nat)(state:Nat→Word)(t:Nat):Nat→Nat
  | 0=>time (state t).length+1
  | k+1=>time (state t).length+1+loopBudget time state (t+1) k

theorem repeat_with {n:Nat}(M:TM n)(f:Word→Bool)(next:Word→Word)(time:Nat→Nat)
    (hm:CleanComputesWithin M (taggedWith f next) time)
    (state:Nat→Word)(B:Nat)
    (hf:∀ t,f (state t)=true↔t=B)
    (hn:∀ t,next (state t)=state (t+1))
    (t k:Nat)(he:t+k=B):
    ∃ u,u≤loopBudget time state t k ∧
      let L:=RepeatUntilReject.machine (body M)
      let c:=steps L (initConfig L (state t)) u
      c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (state B)) := by
  induction k generalizing t with
  | zero=>
    have ht:t=B:=by omega
    have h:f (state t)=true:=(hf _).mpr ht
    obtain ⟨j,hj,hr⟩:=body_run_with M f next time hm (state t)
    let c:=steps (body M) (initConfig (body M) (state t)) j
    have hstate:c.state=.halted .reject:=by simpa [h,decision] using hr.1
    have hEq:c=⟨.halted .reject,c.tape⟩:=config_state_eq c _ hstate
    obtain ⟨u,hu,hstop⟩:=RepeatUntilReject.stop (body M) _ _ j hEq
    refine ⟨u,?_,?_⟩
    · exact hu.trans hj
    · dsimp only [initConfig]
      rw [hstop]
      have hTape:Tape.TapeEquiv c.tape (initTape (state t)):=by simpa only [h,if_true] using hr.2
      exact ⟨rfl,ht ▸ hTape⟩
  | succ k ih=>
    have ht:t≠B:=by omega
    have h:f (state t)=false:=Bool.eq_false_of_not_eq_true (fun h=>ht ((hf _).mp h))
    obtain ⟨j,hj,hr⟩:=body_run_with M f next time hm (state t)
    let c:=steps (body M) (initConfig (body M) (state t)) j
    have hstate:c.state=.halted .accept:=by simpa [h,decision] using hr.1
    have hEq:c=⟨.halted .accept,c.tape⟩:=config_state_eq c _ hstate
    obtain ⟨u,hu,hnext⟩:=RepeatUntilReject.next (body M) _ _ j hEq
    obtain ⟨v,hv,hvRun⟩:=ih (t+1) (by omega)
    let L:=RepeatUntilReject.machine (body M)
    have hx:Tape.TapeEquiv c.tape (initTape (state (t+1))):=by
      simpa [h,hn] using hr.2
    have htail:=steps_TapeEquiv L (.running L.start) hx v
    refine ⟨u+v,?_,?_⟩
    · rw [loopBudget];omega
    · dsimp only [initConfig]
      rw [steps_add,hnext]
      exact ⟨htail.1.trans hvRun.1,htail.2.trans hvRun.2⟩

def ctxState (b t d:Nat)(x:Word):Word:=ConePack.encode [U b,U t,U d,x]
def ctxProject : Word→Word:=packFields [nth 0,nth 1,nth 2]
theorem ctxProject_rep:WRep ctxProject:=by
  unfold ctxProject
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> exact nth_rep _
theorem ctxProject_exact (b t d:Nat)(x:Word):ctxProject (ctxState b t d x)=clockState b t d:=by
  unfold ctxProject packFields ctxState clockState
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  rfl

def ctxIncrement:Word→Word:=packFields [nth 0,fun w=>nth 1 w++[true],nth 2,nth 3]
theorem ctxIncrement_rep:WRep ctxIncrement:=by
  unfold ctxIncrement
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact nth_rep 0
  · exact wordComp mark (nth 1) PCMMarker.marker_rep (nth_rep 1)
  · exact nth_rep 2
  · exact nth_rep 3
theorem ctxIncrement_exact (b t d:Nat)(x:Word):ctxIncrement (ctxState b t d x)=ctxState b (t+1) d x:=by
  unfold ctxIncrement packFields ctxState
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  simp [U,List.replicate_add]

theorem ctxState_length (b t d:Nat)(x:Word):(ctxState b t d x).length=2*(b+t+d+x.length)+9:=by
  simp [ctxState,ConePack.encode_exact,U]
  omega

theorem loopBudget_bound (p:PNP.Complexity.Polynomial)(state:Nat→Word)(t k B:Nat)
    (h:∀ i≤t+k,(state i).length≤B):
    loopBudget (PNP.Complexity.Polynomial.eval p) state t k ≤
      (k+1)*(PNP.Complexity.Polynomial.eval p B+1):=by
  induction k generalizing t with
  | zero=>
    simp only [loopBudget,Nat.zero_add,Nat.one_mul]
    exact Nat.add_le_add_right (PNP.Complexity.Polynomial.eval_mono p (h t (by omega))) 1
  | succ k ih=>
    rw [loopBudget]
    have ht:=PNP.Complexity.Polynomial.eval_mono p (h t (by omega))
    have hk:=ih (t+1) (fun i hi=>h i (by omega))
    rw [show k+1+1=(k+1)+1 from rfl,Nat.add_mul,Nat.one_mul]
    omega

theorem actual_context_clock_of_clean
    (nativeClean:∀ f:Word→Word,WRep f→CleanPolyTimeFunction f):
    ∃ n,∃ M:TM n,∃ p:PNP.Complexity.Polynomial,
      ∀ b d:Nat,∀ x:Word,1≤b→
      ∃ u,u≤(b^d+1)*(PNP.Complexity.Polynomial.eval p (2*(b+b^d+d+x.length)+9)+1) ∧
        let c:=steps M (initConfig M (ctxState b 0 d x)) u
        c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (ctxState b (b^d) d x)) := by
  obtain ⟨f,hf,he⟩:=exact_paid_clock_test
  let g:Word→Bool:=f ∘ ctxProject
  have hg:BRep g:=PCMBooleanComp.boolComp f ctxProject hf ctxProject_rep
  obtain ⟨n,M,p,hM⟩:=nativeClean _ (taggedWith_rep g ctxIncrement hg ctxIncrement_rep)
  refine ⟨n+1,RepeatUntilReject.machine (body M),p,?_⟩
  intro b d x hb
  let S:=fun t=>ctxState b t d x
  have hgE:∀ t,g (S t)=true↔t=b^d:=by
    intro t
    change f (ctxProject (ctxState b t d x))=true ↔ _
    rw [ctxProject_exact]
    exact he b t d hb
  obtain ⟨u,hu,hr⟩:=repeat_with M g ctxIncrement _ hM S (b^d) hgE
    (fun t=>ctxIncrement_exact b t d x) 0 (b^d) (by simp)
  refine ⟨u,hu.trans (loopBudget_bound p S 0 (b^d) _ (by intro i hi; change (ctxState b i d x).length≤_; rw [ctxState_length];omega)),hr⟩

#print axioms body_run_with
#print axioms repeat_with
#print axioms ctxProject_rep
#print axioms ctxIncrement_rep
#print axioms actual_context_clock_of_clean
end
end ATG.PaperII.PaidClock2470
