import PaidClock2462
import PNP.TM.CleanTransducer
import PNP.TM.RepeatUntilReject

namespace ATG.PaperII.PaidClock2470
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PNP.TM PNP.Complexity PNP.Strings
open CanonicalClockNative (U)
open ATG.PaperII.NativePaidClock2462
noncomputable section
set_option maxHeartbeats 500000

def clockState (b t d:Nat):Word:=ConePack.encode [U b,U t,U d]

/-- Only one paid unary trial is incremented per pass. On success,
the exact candidate word is preserved, including the paid t field. -/
def increment : Word→Word := packFields [nth 0,fun w=>nth 1 w++[true],nth 2]
theorem increment_rep : WRep increment := by
  unfold increment
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl
  · exact nth_rep 0
  · exact wordComp mark (nth 1) PCMMarker.marker_rep (nth_rep 1)
  · exact nth_rep 2

theorem increment_exact (b t d:Nat):increment (clockState b t d)=clockState b (t+1) d:=by
  unfold increment packFields clockState
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  simp [U,List.replicate_add]

def tagged (f:Word→Bool)(w:Word):Word:=
  [f w]++(if f w then w else increment w)
theorem tagged_rep (f:Word→Bool)(hf:BRep f):WRep (tagged f):=
  ProducerClockFields.append_rep (fun w=>[f w]) (fun w=>if f w then w else increment w)
    (PCMBoolWordFull.boolWord f hf)
    (PCMConditionalWord.ifWord_rep _ _ _ hf PCMIdentity.identity_rep increment_rep)

theorem tagged_exact (f:Word→Bool)(hf:∀ b t d,1≤b→(f (clockState b t d)=true↔t=b^d))
    (b t d:Nat)(hb:1≤b):
    tagged f (clockState b t d)=
      [decide (t=b^d)]++clockState b (if t=b^d then t else t+1) d := by
  by_cases ht:t=b^d
  · have h: f (clockState b t d)=true:=(hf _ _ _ hb).mpr ht
    rw [tagged,h,if_pos rfl,ht]; simp
  · have h: f (clockState b t d)=false:=Bool.eq_false_of_not_eq_true (fun he=>ht ((hf _ _ _ hb).mp he))
    simp [tagged,h,ht,increment_exact]

/-- One real ordinary transition consumes the leading verdict bit. It
erases rather than retaining the tag, so the continuation sees only the
original encoded state and physically blank left tape. -/
def dispatch:TM 1 where
  start:=0
  transition:=fun _ s=>⟨.halted (if s=.one then .reject else .accept),.blank,.right⟩

def decision (isDone:Bool):HaltState:=if isDone then .reject else .accept

theorem dispatch_run (v:Bool)(w:Word):
    let c:=steps dispatch (initConfig dispatch (v::w)) 1
    c.state=.halted (decision v) ∧ Tape.TapeEquiv c.tape (initTape w) := by
  cases v <;> cases w <;>
    simp [dispatch,decision,steps,PNP.TM.step,initConfig,initTape,applyMove,Tape.moveRight,Tape.write,Tape.read,bitToSymbol,Tape.TapeEquiv,Tape.ListEquiv,Tape.getAt] <;> intro i <;> cases i <;> rfl

theorem config_state_eq {n:Nat}(c:PNP.TM.Config n)(s:MachineState n)(h:c.state=s):
    c=⟨s,c.tape⟩ := by
  cases c with
  | mk a tape => cases h; rfl

def body {n:Nat}(M:TM n):TM (n+1):=PNP.TM.seq M dispatch

/-- Composition on actual normalized tape, not exact zipper shape.
The tag is erased and exactly one extra real machine tick is paid. -/
theorem body_run {n:Nat}(M:TM n)(f:Word→Bool)(time:Nat→Nat)
    (hm:CleanComputesWithin M (tagged f) time)
    (w:Word):
    ∃ k,k≤time w.length+1 ∧
      let c:=steps (body M) (initConfig (body M) w) k
      c.state=.halted (decision (f w)) ∧
      Tape.TapeEquiv c.tape (initTape (if f w then w else increment w)) := by
  obtain ⟨k,hk,t,hr,he⟩:=hm w
  let w' := if f w then w else increment w
  have he' : Tape.TapeEquiv t (initTape (f w::w')):=he
  have hphys:=steps_TapeEquiv dispatch (.running dispatch.start) he' 1
  have hcan:=dispatch_run (f w) w'
  let c:=steps dispatch ⟨.running dispatch.start,t⟩ 1
  have hstate:c.state=.halted (decision (f w)):=hphys.1.trans hcan.1
  have htape:Tape.TapeEquiv c.tape (initTape w'):=hphys.2.trans hcan.2
  have heq:c=⟨.halted (decision (f w)),c.tape⟩:=config_state_eq c _ hstate
  obtain ⟨u,hu,hlink⟩:=seq_bounded_runs M dispatch _ _ _ k 1 (decision (f w)) hr heq
  exact ⟨u,by omega,by dsimp only [body,initConfig]; rw [hlink];exact ⟨rfl,htape⟩⟩

/-- The exact finite per-pass time bound over all candidates through
the paid clock. The clock value itself need not be polynomial in the
short input's descriptor degree. -/
def trialBudget (time:Nat→Nat)(b t d:Nat):Nat := time (clockState b t d).length+1
def budget (time:Nat→Nat)(b d t count:Nat):Nat:=
  ((List.range (count+1)).map (fun i=>trialBudget time b (t+i) d)).sum

theorem budget_zero (time:Nat→Nat)(b d t:Nat):budget time b d t 0=trialBudget time b t d:=by
  simp [budget]
theorem budget_succ (time:Nat→Nat)(b d t k:Nat):
    budget time b d t (k+1)=trialBudget time b t d + budget time b d (t+1) k:=by
  simp [budget,List.range_succ_eq_map,List.map_map,Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

/-- Actual RepeatUntilReject loop: runs exactly through the winning unary
candidate, no high-power oracle or nonphysical resets. -/
theorem repeat_paid {n:Nat}(M:TM n)(f:Word→Bool)(time:Nat→Nat)
    (hm:CleanComputesWithin M (tagged f) time)
    (hf:∀ b t d,1≤b→(f (clockState b t d)=true↔t=b^d))
    (b d t k:Nat)(hb:1≤b)(he:t+k=b^d):
    ∃ u,u≤budget time b d t k ∧
      let L:=RepeatUntilReject.machine (body M)
      let c:=steps L (initConfig L (clockState b t d)) u
      c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (clockState b (b^d) d)) := by
  induction k generalizing t with
  | zero=>
    have ht:t=b^d:=by omega
    have h:f (clockState b t d)=true:=(hf _ _ _ hb).mpr ht
    obtain ⟨j,hj,hr⟩:=body_run M f time hm (clockState b t d)
    let c:=steps (body M) (initConfig (body M) (clockState b t d)) j
    have hstate:c.state=.halted .reject:=by simpa [h,decision] using hr.1
    have hEq:c=⟨.halted .reject,c.tape⟩:=config_state_eq c _ hstate
    obtain ⟨u,hu,hstop⟩:=RepeatUntilReject.stop (body M) _ _ j hEq
    refine ⟨u,?_,?_⟩
    · rw [budget_zero];exact hu.trans hj
    · dsimp only [initConfig]
      rw [hstop]
      have hTape:Tape.TapeEquiv c.tape (initTape (clockState b t d)):=by simpa only [h,if_true] using hr.2
      exact ⟨rfl,ht ▸ hTape⟩
  | succ k ih=>
    have ht:t≠b^d:=by omega
    have h:f (clockState b t d)=false:=Bool.eq_false_of_not_eq_true (fun h=>ht ((hf _ _ _ hb).mp h))
    obtain ⟨j,hj,hr⟩:=body_run M f time hm (clockState b t d)
    let c:=steps (body M) (initConfig (body M) (clockState b t d)) j
    have hstate:c.state=.halted .accept:=by simpa [h,decision] using hr.1
    have hEq:c=⟨.halted .accept,c.tape⟩:=config_state_eq c _ hstate
    obtain ⟨u,hu,hnext⟩:=RepeatUntilReject.next (body M) _ _ j hEq
    obtain ⟨v,hv,hvRun⟩:=ih (t+1) (by omega)
    let L:=RepeatUntilReject.machine (body M)
    have hx:Tape.TapeEquiv c.tape (initTape (clockState b (t+1) d)):=by
      simpa [h,increment_exact] using hr.2
    have htail:=steps_TapeEquiv L (.running L.start) hx v
    refine ⟨u+v,?_,?_⟩
    · rw [budget_succ];change j≤trialBudget time b t d at hj;omega
    · dsimp only [initConfig]
      rw [steps_add,hnext]
      exact ⟨htail.1.trans hvRun.1,htail.2.trans hvRun.2⟩


theorem clockState_length (b t d:Nat):(clockState b t d).length=2*(b+t+d)+7:=by
  simp [clockState,ConePack.encode_exact,U]
  omega

theorem sum_le_scale (L:List Nat)(B:Nat)(h:∀ x∈L,x≤B):
    L.sum≤L.length*B:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    have ha:=h a (by simp)
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp [Nat.succ_mul]
    omega

theorem budget_poly (p:PNP.Complexity.Polynomial)(b d t k:Nat):
    budget (PNP.Complexity.Polynomial.eval p) b d t k ≤
      (k+1)*(PNP.Complexity.Polynomial.eval p (2*(b+(t+k)+d)+7)+1):=by
  unfold budget
  have h:=sum_le_scale ((List.range (k+1)).map
    (fun i=>trialBudget (PNP.Complexity.Polynomial.eval p) b (t+i) d))
    (PNP.Complexity.Polynomial.eval p (2*(b+(t+k)+d)+7)+1) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
      have hk:i<k+1:=List.mem_range.mp hi
      unfold trialBudget
      rw [clockState_length]
      apply Nat.add_le_add_right
      apply PNP.Complexity.Polynomial.eval_mono
      omega)
  simpa using h

/-- The physical counter under the one remaining general clean native
transducer bridge; exact ordinary runtime and paid polynomial bound,
with no dependence on any final BRCP answer. -/
theorem actual_paid_clock_of_clean
    (nativeClean : ∀ f:Word→Word,WRep f→CleanPolyTimeFunction f):
    ∃ n,∃ M:TM n,∃ p:PNP.Complexity.Polynomial,∀ b d:Nat,1≤b→
      ∃ k,k≤(b^d+1)*(PNP.Complexity.Polynomial.eval p (2*(b+b^d+d)+7)+1) ∧
        let c:=steps M (initConfig M (clockState b 0 d)) k
        c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (clockState b (b^d) d)) := by
  obtain ⟨f,hf,he⟩:=exact_paid_clock_test
  obtain ⟨n,M,p,hM⟩:=nativeClean (tagged f) (tagged_rep f hf)
  refine ⟨n+1,RepeatUntilReject.machine (body M),p,?_⟩
  intro b d hb
  obtain ⟨k,hk,hr⟩:=repeat_paid M f (PNP.Complexity.Polynomial.eval p) hM he b d 0 (b^d) hb (by simp)
  exact ⟨k,hk.trans (by simpa using budget_poly p b d 0 (b^d)),hr⟩

#print axioms increment_rep
#print axioms tagged_rep
#print axioms dispatch_run
#print axioms body_run
#print axioms repeat_paid
#print axioms budget_poly
#print axioms actual_paid_clock_of_clean
end
end ATG.PaperII.PaidClock2470
