import PaperIIPCMTotalSerial
import PaperIISourceMarkerClosure
import PaperIISourceEnumeration

/-! A computable descriptor-to-source map, not the noncomputable
surjection onto the subtype of arbitrary total machines. Re-use the
actual clock/timeout/output buffering compiler and prove the exact
source stopping bound and output for its explicit selected code. -/
namespace ATG.PaperII.PCMSourceNormalization
open PaperI.Native PCMKernelClosure PCMClocked PCMEnum
open PCMNormalizeSearch
open SourceModel SourceMarkerClosure
set_option maxHeartbeats 1500000

def normalizedSpec (P:PCMSearchTwin.Spec)(e:Nat):PCMSearchTwin.Spec:=
  suppress (PCMSearchWrapper.spec (PCMTwoClockWrapper.spec (PCMSearchBuffer.spec P) (e+1))
    (PCMTwoClockWrapper.swap (e+1)))

def normalizedDegree (e:Nat):Nat:=2*(e+1)+14

theorem normalizedSpec_run (P:PCMSearchTwin.Spec)(e:Nat)(F:Word)(T:Nat)
    (hT:(F.length+2)^(normalizedDegree e)≤T):
    ∃ t≤(F.length+2)^(normalizedDegree e),
      (baseRun (normalizedSpec P e) F T t).state=(normalizedSpec P e).q ∧
      (baseRun (normalizedSpec P e) F T t).output=searchValue (PCMSearchTwin.routine P e) (mark F) := by
  let d:=e+1
  let Q:=PCMTwoClockWrapper.spec (PCMSearchBuffer.spec P) d
  let M:=PCMTwoClockWrapper.swap d
  let R:=PCMSearchWrapper.spec Q M
  change ∃ t≤(F.length+2)^(2*d+14),
    (baseRun (suppress R) F T t).state=(suppress R).q ∧
    (baseRun (suppress R) F T t).output=searchValue (PCMSearchTwin.routine P e) (mark F)
  let b:=F.length+2
  let L:=b^d
  have hb:2≤b:=by dsimp [b];omega
  obtain ⟨hcap,hbound⟩:=PCMRunSearchFull.cap_bound b d hb
  change PCMFiveSector.offset 0 L 5≤b^(2*d+14) at hcap
  obtain ⟨n,z,hn,hr,hs,ho⟩:=PCMRunSearchFull.full_run P d F T (hcap.trans hT)
  change n≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15 at hn
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+6*L+15≤b^(2*d+14) at hbound
  have hrun:baseRun R F T n=z:=hr
  have ht:(baseRun R F T n).state=R.q:=by rw [hrun];exact hs
  have hO:(baseRun R F T n).output=mark (searchValue (PCMSearchTwin.routine P e) (mark F)):=by
    rw [hrun,PCMRunSearchFull.source_value];exact ho
  obtain ⟨t,htn,hstate,hout⟩:=suppressTerminal R F T n _ (wrapperMarker Q M) ht hO
  exact ⟨t,htn.trans (hn.trans hbound),hstate,hout⟩

def normalizedSource (P:PCMSearchTwin.Spec)(e:Nat):SourceModel.Routine:=
  PCMTotalSerial.ofSpec (normalizedSpec P e) (normalizedDegree e)
    (fun F=>searchValue (PCMSearchTwin.routine P e) (mark F)) (normalizedSpec_run P e)

theorem normalizedSource_value (P:PCMSearchTwin.Spec)(e:Nat)(F:Word):
    value (normalizedSource P e) F=searchValue (PCMSearchTwin.routine P e) (mark F) :=
  PCMTotalSerial.ofSpec_value _ _ _ _ F

/-- Deterministic compile from the original enumerated clocked routine,
falling back to the genuine terminating empty source for malformed code. -/
def sourceOf (r:PCMEnum.Routine):SourceModel.Routine:=
  match h:parseMarked .search r.code with
  | none=>SourceEnumeration.emptyRoutine
  | some C=>normalizedSource (PCMSearchDecode.decode C (PCMSearchDecode.parsed_legal h)) r.degreeWord.length

theorem sourceOf_value (r:PCMEnum.Routine)(F:Word):
    value (sourceOf r) F=searchRaw r F :=by
  unfold sourceOf
  split
  · rename_i h
    simp [SourceEnumeration.empty_value,searchRaw,searchValue,actualLast,h]
  · rename_i C h
    rw [normalizedSource_value]
    exact PCMSearchDecode.decode_value h F

/-- Strip exactly one last bit of any PCM output. On genuinely marked
outputs this is the inverse of mark; malformed values are not identified
with a valid witness without a separate canonicalization argument. -/
def rawSource (r:PCMEnum.Routine):SourceModel.Routine:=stripRoutine (sourceOf r)

theorem rawSource_value (r:PCMEnum.Routine)(F:Word):
    value (rawSource r) F=(searchRaw r F).dropLast :=by
  rw [rawSource,strip_value,sourceOf_value]

def sourceAt (j:Nat):SourceModel.Routine:=rawSource (routineAt j)

theorem sourceAt_unary (j m:Nat):
    value (sourceAt j) (List.replicate m true)=(PCMClockedChecker.H j m).dropLast:=rawSource_value _ _

#print axioms normalizedSpec_run
#print axioms normalizedSource_value
#print axioms sourceOf
#print axioms sourceOf_value
#print axioms rawSource_value
#print axioms sourceAt_unary
end ATG.PaperII.PCMSourceNormalization
