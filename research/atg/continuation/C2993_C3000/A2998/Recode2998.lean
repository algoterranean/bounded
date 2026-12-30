import NativeOuter2998
import RawFields2998
import Forward2990
namespace A2998
open A2966 A2982 A2990 A2958 A2942 PNP.TM
open ATG.PaperII (Word)
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.ConventionalNativeController
open ATG.PaperII.CanonicalRecords ATG.PaperII.SaturatedSourceHull
open ATG.PaperII
open PaperI.ConventionalInit PNP.Complexity
noncomputable section
set_option maxHeartbeats 1000000

def reverseDegree (u:Word):Word:=degreeWord (u.length-1+3)

theorem degree_length (d:Nat):(degreeWord d).length=d+1:=by simp [degreeWord,unaryBits,mark]

theorem reverseDegree_exact (d:Nat):reverseDegree (degreeWord d)=degreeWord (d+3):=by simp [reverseDegree,degree_length]

/-- Every arbitrary accepted raw ordinary Q reply converts to the old
native field checker for the single fixed compiled native code/degree. -/
theorem reverse_raw_Q (E F u challenge z:Word)(h:checkWordQ E F u challenge z=true):
    nativeQ (revCode E) F (reverseDegree u) challenge (convert E F u challenge z)=true:=by
  obtain ⟨n,M,raw,c,he,hf,hz,hu,hc⟩:=raw_accepted_fields E F u challenge z h
  have hF:=unmark_exact hf
  have hconv:convert E F u challenge z=replyWord (build M raw c):=by
    unfold convert
    rw [if_pos h,he,hf,hz]
  have hcode:revCode E=markedCode .decision (PCMDecisionFull.code (spec M)):=by
    unfold revCode
    rw [he]
  let A:=PCMDecisionFull.code (spec M)
  let r:=build M raw c
  obtain ⟨hpos,hcap,hdeg,hyes,htrace,hclock,hfirst,hstate,hv⟩:=build_exact M raw challenge c hc
  have hterm:∃ W,Term A raw r.degree r.elapsed (records A raw r.elapsed) W:=
    (term_clock_exact A raw _ _ _).mpr ⟨by change 0<(build M raw c).degree; omega,hfirst,packedClock_sound (by omega) hpos hclock⟩
  have hV:NativeVerdict A r.degree raw r.elapsed r.trace r.clock r.yes:=⟨hterm,htrace,hclock,hstate⟩
  rw [hconv,hcode,hF,hu,reverseDegree_exact,←hdeg]
  exact nativeQ_complete A raw challenge r (serialize_exact _ _ (PCMDecisionFull.code_legal _)) hV hv

def forwardDegree (p:Polynomial)(u:Word):Word:=degreeWord (2*(u.length-1)+slack p)

def forwardRaw {n:Nat}(M:TM n)(p:Polynomial)(E F u z:Word):Word :=
  match parseReply z with
  | none=>[]
  | some r=>forwardReply M p E F (unaryBits r.elapsed) u r.assignment r.yes

theorem forward_raw_Q :
    ∃ n,∃ M:TM n,∃ p:Polynomial,∀ E F u challenge z,
      nativeQ E F u challenge z=true →
      checkWordQ (compile E (seq M initializer) extendGrid) F
      (forwardDegree p u) challenge (forwardRaw M p E F u z)=true:=by
  obtain ⟨n,M,p,hM⟩:=actual_forward_builder
  refine ⟨n,M,p,?_⟩
  intro E F u challenge z h
  obtain ⟨r,A,raw,hr,hu,he,hf,hV,hv⟩:=nativeQ_sound E F u challenge z h
  have hF:=unmark_exact hf
  have ha:=serialize_exact .decision A (ATG.PaperII.FairProducer.parsed_legal E A he)
  have h :=hM A ha raw challenge r.assignment r.elapsed r.degree r.yes r.trace r.clock hV (by simpa [hF] using hv)
  unfold forwardRaw
  rw [hr,hu,hF]
  have hd:forwardDegree p (degreeWord r.degree)=degreeWord (2*r.degree+slack p):=by simp [forwardDegree,degree_length]
  rw [hd]
  unfold compile forwardReply
  rw [he,unmark_mark]
  unfold compile forwardReply at h
  rw [ha,unmark_mark] at h
  exact h

#print axioms degree_length
#print axioms reverseDegree_exact
#print axioms reverse_raw_Q
#print axioms forward_raw_Q
end
end A2998
