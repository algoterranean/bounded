import TagShim2471
import PhysicalCost

namespace ATG.PaperII.BatchPhysical2471
open ATG.PaperII.BatchPhysical2451 ATG.PaperII.BatchPhysical2459
open ATG.PaperII.BatchRuntime2443
open ATG.PaperII.BatchModel (Raw Row)
open ATG.PaperII.PCMEnum (Routine)
open PNP.TM PNP.TM.Tape PNP.Strings
noncomputable section
set_option maxHeartbeats 1600000

def taggedResult (r:Routine)(m:Nat)(F:Raw)(ij:Pair)(ps:List Pair):Raw:=
  match guardStage r m F ij with
  | none=>taggedContinue m F ps
  | some row=>taggedAnswer row.bit

/-- Actual ordinary core can use only canonical bitstrings and a tagged
result, with the exact stage-specific paid execution bound. This local
contract is not postulated as a new complexity axiom. -/
def TaggedCore {n:Nat}(M:TM n)(r:Routine)(C e:Nat):Prop:=
  ∀ m F ij ps, Suffix m (ij::ps) →
    (RawParser.parse (PaperI.Native.mark F)).isSome=true →
    CleanOutputsWithin M (taggedEntry m F (ij::ps)) (taggedResult r m F ij ps)
      (stageBudget r C e m F ij)

def TaggedMalformed {n:Nat}(M:TM n)(C d:Nat):Prop:=
  ∀ m F,(RawParser.parse (PaperI.Native.mark F)).isSome=false →
    CleanOutputsWithin M (taggedEntry m F (schedule m)) (taggedAnswer false)
      (C*(m+F.length+2)^d+C)

def actualBody {n:Nat}(M:TM n):TM (2+n+2):=
  seq (seq entry M) exit

theorem run_tagged_prefix {n:Nat}(M:TM n)(m:Nat)(F:Raw)(ps:List Pair)(out:Raw)(B:Nat)
    (h:CleanOutputsWithin M (taggedEntry m F ps) out B):
    ∃ t,t≤B+2 ∧ ∃ tape,
      steps (seq entry M) ⟨.running (seq entry M).start,stateTape m F ps⟩ t=
        ⟨.halted .accept,tape⟩ ∧ TapeEquiv tape (initTape out):=by
  obtain ⟨u,hu,hentry⟩:=entry_state m F ps
  obtain ⟨k,hk,tape,hM,he⟩:=h
  obtain ⟨t,ht,hr⟩:=seq_bounded_runs entry M _ _ _ u k .accept hentry hM
  exact ⟨t,by omega,tape,hr,he⟩

/-- Real wrapper costs at most four extra physical transitions. Its
accept and reject branches exactly match the corrected infinite-tape
body contract; no impossible allocated-tape equality is asserted. -/
theorem tagged_body_equiv {n:Nat}(M:TM n)(r:Routine)(C e:Nat)(h:TaggedCore M r C e):
    BodyEquiv (actualBody M) r (stageBudget r (C+4) e):=by
  intro m F ij ps hs hlegal
  have hCore:=h m F ij ps hs hlegal
  obtain ⟨t,ht,tape,hr,he⟩:=run_tagged_prefix M m F (ij::ps) _ _ hCore
  have hbound:stageBudget r C e m F ij+4≤stageBudget r (C+4) e m F ij:=by
    unfold stageBudget
    rw [Nat.add_mul]
    omega
  cases hstage:guardStage r m F ij with
  | none =>
    have he':TapeEquiv tape (initTape (taggedContinue m F ps)):=by
      simpa [taggedResult,hstage] using he
    obtain ⟨out,hex,hout⟩:=run_of_tapeEquiv exit he' (exit_state m F ij ps hs)
    obtain ⟨k,hk,hfinal⟩:=seq_bounded_runs (seq entry M) exit _ _ _ t 1 .accept hr hex
    refine ⟨k,by omega,?_⟩
    simp only [hstage]
    change (steps (actualBody M) _ k).state=.halted .accept ∧
      TapeEquiv (steps (actualBody M) _ k).tape (stateTape m F ps)
    rw [actualBody,hfinal]
    exact ⟨rfl,hout⟩
  | some row =>
    have he':TapeEquiv tape (initTape (taggedAnswer row.bit)):=by
      simpa [taggedResult,hstage] using he
    let z:=steps exit ⟨.running exit.start,initTape (taggedAnswer row.bit)⟩ 2
    have hz:z.state=.halted .reject ∧ TapeEquiv z.tape (answerTape row.bit):=exit_answer row.bit
    have heq:z=⟨.halted .reject,z.tape⟩:=config_state_eq z _ hz.1
    obtain ⟨out,hex,hout⟩:=run_of_tapeEquiv exit he' heq
    obtain ⟨k,hk,hfinal⟩:=seq_bounded_runs (seq entry M) exit _ _ _ t 2 .reject hr hex
    refine ⟨k,by omega,?_⟩
    simp only [hstage]
    change (steps (actualBody M) _ k).state=.halted .reject ∧
      TapeEquiv (steps (actualBody M) _ k).tape (answerTape row.bit)
    rw [actualBody,hfinal]
    exact ⟨rfl,hout.trans hz.2⟩

theorem tagged_malformed_equiv {n:Nat}(M:TM n)(C d:Nat)(h:TaggedMalformed M C d):
    MalformedEquiv (actualBody M) (C+4) d:=by
  intro m F hbad
  obtain ⟨t,ht,tape,hr,he⟩:=run_tagged_prefix M m F (schedule m) _ _ (h m F hbad)
  let z:=steps exit ⟨.running exit.start,initTape (taggedAnswer false)⟩ 2
  have hz:z.state=.halted .reject ∧ TapeEquiv z.tape (answerTape false):=exit_answer false
  have heq:z=⟨.halted .reject,z.tape⟩:=config_state_eq z _ hz.1
  obtain ⟨out,hex,hout⟩:=run_of_tapeEquiv exit he heq
  obtain ⟨k,hk,hfinal⟩:=seq_bounded_runs (seq entry M) exit _ _ _ t 2 .reject hr hex
  refine ⟨k,?_,?_⟩
  · rw [Nat.add_mul]
    omega
  · change (steps (actualBody M) _ k).state=.halted .reject ∧
      TapeEquiv (steps (actualBody M) _ k).tape (answerTape false)
    rw [actualBody,hfinal]
    exact ⟨rfl,hout.trans hz.2⟩

#print axioms run_tagged_prefix
#print axioms tagged_body_equiv
#print axioms tagged_malformed_equiv
end
end ATG.PaperII.BatchPhysical2471
