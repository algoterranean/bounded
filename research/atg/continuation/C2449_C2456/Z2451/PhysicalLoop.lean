import RuntimeCost
import GuardedBRCP2449
import PrefixLiteral
import PNP.TM.RepeatUntilReject
import PaperIIReverseActual1069
/-! One physical ordinary loop linked into the actual five-work-tape
native reverse compiler. The only remaining source implementation is
the single stage body, including its exact tape-update contract. This
does not assume any final native solver or complete runtime history. -/
namespace ATG.PaperII.BatchPhysical2451
open BatchRuntime2443
open ATG.PaperII.BatchRuntime2449 (legalGenerator)
open BatchModel (Raw Row Pack Checker)
open PCMEnum (Routine)
open PNP.TM
open ATG.PaperII.BatchPrefixRuntime (full)
noncomputable section
set_option maxHeartbeats 1200000

abbrev Pair := Nat×Nat

def guardStage (r:Routine)(m:Nat)(F:Raw)(ij:Pair):Option Row:=
  match produced ij.2 m with
  | none=>none
  | some p=>BatchModel.acceptedMatch (nativeChecker r) m (PaperI.Native.mark F) (legalGenerator ij.1 m,p)

/-- Actual lazy runtime over the normalized source descriptors. -/
def guardedRuntime (r:Routine)(m:Nat)(F:Raw):List Pair→Option (Pair×Row)
  | []=>none
  | ij::ps=>match guardStage r m F ij with
    | some row=>some (ij,row)
    | none=>guardedRuntime r m F ps

theorem guarded_prefix_stable (r:Routine)(m:Nat)(F:Raw)(ps qs:List Pair)(v:Pair×Row)
    (h:guardedRuntime r m F ps=some v):
    guardedRuntime r m F (ps++qs)=some v:=by
  induction ps with
  | nil=>simp [guardedRuntime] at h
  | cons p ps ih=>
    cases hs:guardStage r m F p with
    | none=>
      have hh:=ih (by simpa [guardedRuntime,hs] using h)
      simp [guardedRuntime,hs,hh]
    | some row=>simpa [guardedRuntime,hs] using h

theorem guarded_success (r:Routine)(m:Nat)(F:Raw)(ps:List Pair)(ij:Pair)(row:Row)
    (hi:ij∈ps)(hs:guardStage r m F ij=some row):
    ∃ v,guardedRuntime r m F ps=some v:=by
  induction ps with
  | nil=>simp at hi
  | cons p ps ih=>
    cases he:guardStage r m F p with
    | some a=>exact ⟨(p,a),by simp [guardedRuntime,he]⟩
    | none=>
      rcases List.mem_cons.mp hi with h|h
      · rw [h] at hs
        rw [hs] at he
        contradiction
      · obtain ⟨v,hv⟩:=ih h
        exact ⟨v,by simp [guardedRuntime,he,hv]⟩

def schedule (m:Nat):List Pair:=FiniteFairIndices.squarePrefix m

def pairWord (p:Pair):Raw:=ConePack.encode [sourceSeed p.1,sourceSeed p.2]
def statePayload (m:Nat)(F:Raw)(ps:List Pair):Raw:=
  ConePack.encode [sourceSeed m,F,ConePack.encode (ps.map pairWord)]

/-- The initial entry is the literal conventional physical input. Later
entry tapes are marked workspace frames holding the exact remaining
suffix, not an already precomputed collection of packs. -/
def stateTape (m:Nat)(F:Raw)(ps:List Pair):Tape:=
  if ps=schedule m then initTape (full (List.replicate m true) F)
  else ⟨[],Symbol.mark,(statePayload m F ps).map bitToSymbol⟩

def answerTape (b:Bool):Tape:=⟨[],bitToSymbol b,[]⟩

theorem state_initial (m:Nat)(F:Raw):
    stateTape m F (schedule m)=initTape (full (List.replicate m true) F):=by simp [stateTape]

/-- Real two-verdict one-state physical ordinary program. It tests the
actual answer cell written by the body at its terminal return. -/
def verdictMachine:TM 1 where
  start:=0
  transition:=fun _ s=>⟨.halted (if s=Symbol.one then .accept else .reject),s,.stay⟩

def verdict (b:Bool):HaltState:=if b then .accept else .reject

theorem verdict_run (b:Bool):
    steps verdictMachine ⟨.running verdictMachine.start,answerTape b⟩ 1=
      ⟨.halted (verdict b),answerTape b⟩:=by
  cases b <;> rfl

def linked {n:Nat}(body:TM n):TM (n+1):=
  seq (RepeatUntilReject.machine body) verdictMachine

/-- Explicit physical subroutine interface: one stage, not the final
solver. It runs the actual current normalized descriptor pair, returns
ACCEPT to continue on miss, or REJECT with the literal answer cell on
match. Exhaustion produces rejecting answer. The budget is per-stage
source simulation ticks plus paid data operations. -/
def BodyContract {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat):Prop:=
  (∀ m F ij ps,(RawParser.parse (PaperI.Native.mark F)).isSome=true →
    ∃ t,t≤budget m F ij ∧
      steps body ⟨.running body.start,stateTape m F (ij::ps)⟩ t =
        match guardStage r m F ij with
        | none=>⟨.halted .accept,stateTape m F ps⟩
        | some row=>⟨.halted .reject,answerTape row.bit⟩) ∧
  (∀ m F,(RawParser.parse (PaperI.Native.mark F)).isSome=true → ∃ t, t≤m+F.length+3 ∧
    steps body ⟨.running body.start,stateTape m F []⟩ t =
      ⟨.halted .reject,answerTape false⟩)

/-- Actual linked run consumes precisely only the stage prefix up to
the first match. No later high-degree descriptor is run. -/
def runBudget (r:Routine)(b:Nat→Raw→Pair→Nat)(m:Nat)(F:Raw):List Pair→Nat
  | []=>0
  | ij::ps=>b m F ij+if (guardStage r m F ij).isSome then 0 else runBudget r b m F ps

theorem runBudget_prefix_stable (r:Routine)(b:Nat→Raw→Pair→Nat)(m:Nat)(F:Raw)
    (ps qs:List Pair)(v:Pair×Row)(h:guardedRuntime r m F ps=some v):
    runBudget r b m F (ps++qs)=runBudget r b m F ps:=by
  induction ps with
  | nil=>simp [guardedRuntime] at h
  | cons p ps ih=>
    cases hs:guardStage r m F p with
    | none=>
      have hh:=ih (by simpa [guardedRuntime,hs] using h)
      simp [runBudget,hs,hh]
    | some row=>simp [runBudget,hs]

theorem physical_loop {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat)
    (hb:BodyContract body r budget)(m:Nat)(F:Raw)(ps:List Pair)(v:Pair×Row)
    (hlegal:(RawParser.parse (PaperI.Native.mark F)).isSome=true)
    (h:guardedRuntime r m F ps=some v):
    ∃ t,t≤runBudget r budget m F ps ∧
      steps (RepeatUntilReject.machine body)
        ⟨.running (RepeatUntilReject.machine body).start,stateTape m F ps⟩ t=
        ⟨.halted .accept,answerTape v.2.bit⟩:=by
  induction ps with
  | nil=>simp [guardedRuntime] at h
  | cons ij ps ih=>
    obtain ⟨t,ht,hr⟩:=hb.1 m F ij ps hlegal
    cases hs:guardStage r m F ij with
    | some row=>
      have he : (ij,row)=v:=by simpa [guardedRuntime,hs] using h
      subst v
      rw [hs] at hr
      obtain ⟨u,hu,huv⟩:=RepeatUntilReject.stop body _ _ t hr
      exact ⟨u,by simp [runBudget,hs];omega,huv⟩
    | none=>
      rw [hs] at hr
      obtain ⟨u,hu,huv⟩:=RepeatUntilReject.next body _ _ t hr
      obtain ⟨z,hz,hzz⟩:=ih (by simpa [guardedRuntime,hs] using h)
      refine ⟨u+z,?_,?_⟩
      · simp [runBudget,hs];omega
      · rw [steps_add,huv,hzz]

theorem linked_run {n:Nat}(body:TM n)(r:Routine)(budget:Nat→Raw→Pair→Nat)
    (hb:BodyContract body r budget)(m:Nat)(F:Raw)(v:Pair×Row)
    (hlegal:(RawParser.parse (PaperI.Native.mark F)).isSome=true)
    (h:guardedRuntime r m F (schedule m)=some v):
    ∃ t,t≤runBudget r budget m F (schedule m)+1 ∧
      (steps (linked body) (initConfig (linked body) (full (List.replicate m true) F)) t).state =
        .halted (verdict v.2.bit):=by
  obtain ⟨t,ht,hr⟩:=physical_loop body r budget hb m F _ _ hlegal h
  obtain ⟨u,hu,hfinal⟩:=seq_bounded_runs (RepeatUntilReject.machine body) verdictMachine
    _ _ _ t 1 (verdict v.2.bit) hr (verdict_run _)
  rw [state_initial] at hfinal
  exact ⟨u,by omega,congrArg Config.state hfinal⟩

/-- Malformed raw bodies must reject before evaluating later stages. -/
def MalformedContract {n:Nat}(body:TM n)(C d:Nat):Prop:=
  ∀ m F,(RawParser.parse (PaperI.Native.mark F)).isSome=false →
    ∃ t,t≤C*(m+F.length+2)^d+C ∧
      steps body ⟨.running body.start,stateTape m F (schedule m)⟩ t=
        ⟨.halted .reject,answerTape false⟩

theorem linked_malformed {n:Nat}(body:TM n)(C d:Nat)
    (hm:MalformedContract body C d)(m:Nat)(F:Raw)
    (hf:(RawParser.parse (PaperI.Native.mark F)).isSome=false):
    ∃ t,t≤C*(m+F.length+2)^d+C+1 ∧
      (steps (linked body) (initConfig (linked body) (full (List.replicate m true) F)) t).state=
        .halted .reject:=by
  obtain ⟨t,ht,hbody⟩:=hm m F hf
  obtain ⟨u,hu,hr⟩:=RepeatUntilReject.stop body _ _ t hbody
  obtain ⟨v,hv,hfinal⟩:=seq_bounded_runs (RepeatUntilReject.machine body) verdictMachine
    _ _ _ u 1 (verdict false) hr (verdict_run _)
  rw [state_initial] at hfinal
  exact ⟨v,by omega,congrArg Config.state hfinal⟩

#print axioms linked_malformed
#print axioms guarded_prefix_stable
#print axioms guarded_success
#print axioms verdict_run
#print axioms runBudget_prefix_stable
#print axioms physical_loop
#print axioms linked_run
end
end ATG.PaperII.BatchPhysical2451
