import PhysicalLoop
import PNP.TM.TapeEquivStep
namespace ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchPhysical2451 PNP.TM
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchModel (Raw Row)
open ATG.PaperII.PCMEnum (Routine)
noncomputable section
def cells (t:Tape):Nat:=t.left.length+1+t.right.length
theorem cells_write (t:Tape)(s:Symbol):cells (t.write s)=cells t:=rfl
theorem cells_move (t:Tape)(d:Direction):cells t≤cells (applyMove t d):=by
  cases t with
  | mk L h R =>
    cases d <;> cases L <;> cases R <;> simp [cells,applyMove,Tape.moveLeft,Tape.moveRight] <;> omega
theorem step_cells {n:Nat}(M:TM n)(c:Config n):cells c.tape≤cells (step M c).tape:=by
  cases c with
  | mk s t =>
    cases s with
    | halted h => simp [step]
    | running q =>
      exact cells_move (t.write (M.transition q t.read).write) _
theorem steps_cells {n:Nat}(M:TM n)(c:Config n)(k:Nat):cells c.tape≤cells (steps M c k).tape:=by
  induction k with
  | zero => simp
  | succ k ih=> exact Nat.le_trans ih (step_cells M _)
theorem answerTape_cells (b:Bool):cells (answerTape b)=1:=rfl
theorem no_exact_answer_from_nontrivial {n:Nat}(M:TM n)(c:Config n)(k:Nat)(b:Bool)
    (h:1<cells c.tape): (steps M c k).tape ≠ answerTape b:=by
  intro he
  have hl:=steps_cells M c k
  rw [he,answerTape_cells] at hl
  omega

def Suffix (m:Nat)(ps:List Pair):Prop:= ∃ pre, schedule m=pre++ps
theorem suffix_initial (m:Nat):Suffix m (schedule m):=⟨[],rfl⟩
theorem suffix_tail {m:Nat}{p:Pair}{ps:List Pair}(h:Suffix m (p::ps)):Suffix m ps:=by
  obtain ⟨pre,hpre⟩:=h
  exact ⟨pre++[p],by simpa using hpre⟩

theorem config_state_eq {n:Nat}(c:Config n)(s:MachineState n)(h:c.state=s):
    c=⟨s,c.tape⟩:=by
  cases c with
  | mk a t => cases h; rfl

/-- Repaired physical contract: only reachable suffixes, and physically equal
infinite tapes rather than impossible exact zipper allocations. -/
def BodyEquiv {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat):Prop:=
  ∀ m F ij ps, Suffix m (ij::ps) → (RawParser.parse (PaperI.Native.mark F)).isSome=true →
    ∃ t,t≤budget m F ij ∧
      let c:=steps body ⟨.running body.start,stateTape m F (ij::ps)⟩ t
      match guardStage r m F ij with
      | none=>c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (stateTape m F ps)
      | some row=>c.state=.halted .reject ∧ Tape.TapeEquiv c.tape (answerTape row.bit)

def MalformedEquiv {n:Nat}(body:TM n)(C d:Nat):Prop:=
  ∀ m F,(RawParser.parse (PaperI.Native.mark F)).isSome=false →
    ∃ t,t≤C*(m+F.length+2)^d+C ∧
    let c:=steps body ⟨.running body.start,stateTape m F (schedule m)⟩ t
    c.state=.halted .reject ∧ Tape.TapeEquiv c.tape (answerTape false)

theorem loop_equiv {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat)
    (hb:BodyEquiv body r budget)(m:Nat)(F:Raw)(ps:List Pair)(v:Pair×Row)
    (hreach:Suffix m ps)
    (hlegal:(RawParser.parse (PaperI.Native.mark F)).isSome=true)
    (h:guardedRuntime r m F ps=some v):
    ∃ t,t≤runBudget r budget m F ps ∧
      let c:=steps (RepeatUntilReject.machine body)
        ⟨.running (RepeatUntilReject.machine body).start,stateTape m F ps⟩ t
      c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (answerTape v.2.bit):=by
  induction ps with
  | nil=>simp [guardedRuntime] at h
  | cons ij ps ih=>
    obtain ⟨t,ht,hr⟩:=hb m F ij ps hreach hlegal
    let actual := steps body ⟨.running body.start,stateTape m F (ij::ps)⟩ t
    cases hs:guardStage r m F ij with
    | some row=>
      have he:(ij,row)=v:=by simpa [guardedRuntime,hs] using h
      subst v
      simp only [hs] at hr
      have hstate : actual.state=.halted .reject := hr.1
      have heq:actual=⟨.halted .reject,actual.tape⟩:=config_state_eq actual _ hstate
      obtain ⟨u,hu,huv⟩:=RepeatUntilReject.stop body _ _ t heq
      exact ⟨u,by simp [runBudget,hs]; omega,by rw [huv]; exact ⟨rfl,hr.2⟩⟩
    | none=>
      simp only [hs] at hr
      have hstate : actual.state=.halted .accept := hr.1
      have heq:actual=⟨.halted .accept,actual.tape⟩:=config_state_eq actual _ hstate
      obtain ⟨u,hu,huv⟩:=RepeatUntilReject.next body _ _ t heq
      obtain ⟨z,hz,hzz⟩:=ih (suffix_tail hreach) (by simpa [guardedRuntime,hs] using h)
      have heqRun:=steps_TapeEquiv (RepeatUntilReject.machine body)
        (.running (RepeatUntilReject.machine body).start) hr.2 z
      refine ⟨u+z,?_,?_⟩
      · simp [runBudget,hs]; omega
      · rw [steps_add,huv]
        exact ⟨heqRun.1.trans hzz.1,heqRun.2.trans hzz.2⟩

#print axioms steps_cells
#print axioms no_exact_answer_from_nontrivial
#print axioms suffix_tail
#print axioms loop_equiv
end
end ATG.PaperII.BatchPhysical2459
