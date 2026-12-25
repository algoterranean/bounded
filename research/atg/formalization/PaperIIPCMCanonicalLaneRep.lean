import PaperIIPCMFixedLane
import PaperIIPCMRecordCompose

/-! Actual fixed-ordinal compiler for the canonical-producer subset of
the original literal PCM checker. Input word is a genuine ConePack
triple [raw unary-length parameter, original marked formula, original
marked negative certificate]. We reconstruct the exact certificate
from the fixed ordinal and the supplied base word, then independently
evaluate the actual permit, Q, and every fixed-prefix failure predicate.
The reconstruction is a *comparison* against the supplied word, not
permission to replace it by a fabricated certificate. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMCanonicalLane
open PaperI.Native PCMKernelClosure PCMClockedChecker PCMEnum PCMClosure
open PCMRecordFields PCMRecordCompose PCMRecordHeadStep PCMRecordLocal
open PCMTraceDims PCMClocked PCMPayload ConePack
open PCMFixedLane

def parameter : Word→Word:=unaryOf (nth 0)
def formula : Word→Word:=nth 1
def certificate : Word→Word:=nth 2
def base : Word→Word:=fun w=>nth 4 (certificate w)
def inner : Word→Word:=fun w=>mark (pairRaw (formula w) (base w))
def queryRaw : Word→Word:=fun w=>pairRaw (parameter w) (inner w)

theorem parameter_rep:WRep parameter:=unaryOf_rep _ (nth_rep 0)
theorem base_rep:WRep base:=compose_nth_rep 4 2
theorem inner_rep:WRep inner:=PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
  (PCMPairFull.pair _ _ (nth_rep 1) base_rep)
theorem queryRaw_rep:WRep queryRaw:=PCMPairFull.pair _ _ parameter_rep inner_rep

def permitPred (r:Nat)(w:Word):Bool:=PCMExecutable.permit S r (parameter w).length

theorem permitPred_rep (r:Nat):BRep (permitPred r) := by
  obtain ⟨P,hP⟩:=permitP PCMNativeComplete.nativeKernels r
  have h:=PCMBooleanComp.boolComp (decisionRaw P) parameter (decisionRaw_rep P) parameter_rep
  have he:(fun w=>decisionRaw P (parameter w))=permitPred r:=by
    funext w
    change decisionValue P (mark (parameter w))=PCMExecutable.permit S r (parameter w).length
    have hh:=hP (parameter w).length
    have hc:PCMBatch.unaryInput (parameter w).length=mark (parameter w):=by
      simp [PCMBatch.unaryInput,parameter,unaryOf]
    rw [hc] at hh
    apply Bool.eq_iff_iff.mpr
    exact hh
  rwa [he] at h

def qPred (r:Nat)(w:Word):Bool:=decisionRaw (specAt r).2.1 (queryRaw w)
theorem qPred_rep (r:Nat):BRep (qPred r):=
  PCMBooleanComp.boolComp (decisionRaw (specAt r).2.1) queryRaw (decisionRaw_rep _) queryRaw_rep

def witnessAt (j:Nat)(w:Word):Word:=searchRaw (routineAt j) (parameter w)
theorem witnessAt_rep (j:Nat):WRep (witnessAt j):=
  PCMWordCompFull.wordComp (searchRaw (routineAt j)) parameter (PCMNativeComplete.nativeKernels.runSearch _) parameter_rep

def failAt (j:Nat)(w:Word):Bool:= !verifyPair (pairRaw (formula w) (witnessAt j w))
theorem failAt_rep (j:Nat):BRep (failAt j):=
  PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp _ _
    PCMVerifyFull.verify (PCMPairFull.pair _ _ (nth_rep 1) (witnessAt_rep j)))

def failPred (r:Nat)(w:Word):Bool:=(List.range r).all (fun j=>failAt j w)
theorem failPred_rep (r:Nat):BRep (failPred r) := by
  let fs:List (Word→Bool):=(List.range r).map failAt
  have h:=allChecks_rep fs (fun f hf=>by
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
    exact failAt_rep j)
  have he:allChecks fs=failPred r:=by
    funext w
    simp [fs,allChecks,failPred,List.all_map,Function.comp_def]
  rwa [he] at h

def produced (r:Nat)(w:Word):Word:=mark (makeKernel r (queryRaw w))
theorem produced_rep (r:Nat):WRep (produced r):=
  PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
    (PCMWordCompFull.wordComp _ _ (PCMNativeComplete.nativeKernels.produce r) queryRaw_rep)

def canonicalGate (r:Nat)(w:Word):Bool:=
  permitPred r w && qPred r w && failPred r w && eqW (produced r) certificate w

theorem canonicalGate_rep (r:Nat):BRep (canonicalGate r):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (permitPred_rep r) (qPred_rep r))
      (failPred_rep r))
    (eqW_rep _ _ (produced_rep r) (nth_rep 2))

#print axioms parameter_rep
#print axioms base_rep
#print axioms inner_rep
#print axioms queryRaw_rep
#print axioms permitPred_rep
#print axioms qPred_rep
#print axioms witnessAt_rep
#print axioms failAt_rep
#print axioms failPred_rep
#print axioms produced_rep
#print axioms canonicalGate_rep
end ATG.PaperII.PCMCanonicalLane
