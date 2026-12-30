import Caller2990
import OrdinaryBuilder2990
namespace A2990
open A2966 A2982 A2958 A2942 PNP.TM PaperI.Native
open ATG.PaperII (Word)
open ATG.PaperII.Loader ATG.PaperII.CanonicalRecords
open ATG.PaperII.SaturatedSourceHull
open PaperI.ConventionalInit
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 800000

/-- Forward reply from physically supplied source elapsed only. The output
is a raw ordinary certificate word, not a nominal-clock length budget.
The prelude and growth are fixed independently of E,F,d,t. -/
def forwardReply {n:Nat}(M:TM n)(p:Polynomial)(E Fm tWord u a:Word)(yes:Bool):Word:=
  match parseMarked .decision E,unmark Fm with
  | some C,some F=>
    let t:=tWord.length
    let d:=u.length-1
    let B:=p.eval F.length+initializerTime F.length 1+costSum F.length t+1
    certWord (buildOrdinary (seq (seq M initializer) (radixCaller C extendGrid))
      F a B (2*d+slack p) yes)
  | _,_=>[]

theorem actual_forward_builder :
    ∃ n,∃ M:TM n,∃ p:Polynomial,∀ (C:Code)
      (hc:parseMarked .decision (markedCode .decision C)=some C)
      (F challenge assignment:Word)(t d:Nat)(yes:Bool)(z w:Word)
      (h:NativeVerdict C d F t z w yes),
      (if yes then ATG.PaperII.RawParser.verify (mark F) assignment
        else !ATG.PaperII.RawParser.verify (mark F) challenge)=true →
      checkWordQ (compile (markedCode .decision C) (seq M initializer) extendGrid)
        (mark F) (degreeWord (2*d+slack p)) challenge
        (forwardReply M p (markedCode .decision C) (mark F) (unaryBits t) (degreeWord d) assignment yes)=true := by
  obtain ⟨n,M,p,hM⟩:=radix_dynamic_simulation
  refine ⟨n,M,p,?_⟩
  intro C hc F challenge assignment t d yes z w h hv
  obtain ⟨⟨W,hterm⟩,htrace,hclock,hstate⟩:=h
  have hcap: t≤(F.length+2)^d:=packedClock_sound (by omega) hterm.2.1.2.1 hclock
  obtain ⟨k,hk,hks⟩:=hM F C hc t (records C F t) hterm.2.1
  have hs:(steps (seq (seq M initializer) (radixCaller C extendGrid))
      (initConfig (seq (seq M initializer) (radixCaller C extendGrid)) F) k).state=
       .halted (if yes then .accept else .reject):=by
    rw [hks,hstate]
    cases yes <;> simp
  let B:=p.eval F.length+initializerTime F.length 1+costSum F.length t+1
  have hbound:=hk.trans (dynamic_clock_bound p F.length t d hterm.1 hcap)
  have he:=buildOrdinary_exact (seq (seq M initializer) (radixCaller C extendGrid)) F challenge assignment B k (2*d+slack p) yes hs hk (by unfold slack;omega) hbound hv
  unfold forwardReply compile
  rw [hc,unmark_mark]
  simp only [unaryBits,List.length_replicate,degreeWord,mark,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  exact he.2.2.2.2
#print axioms actual_forward_builder
end
end A2990
