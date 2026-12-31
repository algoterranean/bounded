import CoreCert3436
namespace ATG.PAResearch.D3436
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3353 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3393
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.ROOT3407
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def dynWr (o:RowVals A)(j:A.α):A.α:=if j=A.zero then o.w0 else o.w1
noncomputable def dynMv (o:RowVals A)(j:A.α):A.α:=if j=A.zero then o.m0 else o.m1

include P in
theorem dynWrCert3436(q b e r:A.α)(o:RowVals A)
    (h:∀j:Nat,j<6→pairAtI M e (sAction M q b r (num M j)) (actVal A o j)):
    ∀j,ltP A j (num M 2)→pairAtI M e (sAction M q b r j) (dynWr A o j):=by
  intro j hj
  rcases finiteTape A P j hj with rfl|rfl
  · simpa [dynWr,actVal,valsEnv,Arithmetic.push,show num M 0=A.zero by rfl] using h 0 (by decide)
  · have hn:num M 1≠A.zero:=by intro he;have hh:=numInj2981 A P (show num M 1=num M 0 from he);omega
    simpa [dynWr,actVal,valsEnv,Arithmetic.push,hn] using h 1 (by decide)

include P in
theorem dynMvCert3436(q b e r:A.α)(o:RowVals A)
    (h:∀j:Nat,j<6→pairAtI M e (sAction M q b r (num M j)) (actVal A o j)):
    ∀j,ltP A j (num M 2)→pairAtI M e (sAction M q b r ((M).add (sc M (num M 2)) j)) (dynMv A o j):=by
  intro j hj
  rcases finiteTape A P j hj with he|he
  · rw [he,scEq3005 A P,←numSucc2973 A P]
    change pairAtI M e (sAction M q b r (A.add (num M 3) (num M 0))) _
    rw [←numAdd2973 A P]
    simpa [dynMv,actVal,valsEnv,Arithmetic.push] using h 3 (by decide)
  · have hn:num M 1≠A.zero:=by intro hh;have he:=numInj2981 A P (show num M 1=num M 0 from hh);omega
    rw [he,scEq3005 A P,←numSucc2973 A P]
    change pairAtI M e (sAction M q b r (A.add (num M 3) (num M 1))) _
    rw [←numAdd2973 A P]
    simpa [dynMv,actVal,valsEnv,Arithmetic.push,hn] using h 4 (by decide)

-- No assumed simulation step: actual compiled core opcode and historical W, 
-- with externally supplied concrete next-frame functions justified by motion/write.
include P in
theorem actualCoreStep3436(q0 b0 E0 R0 n T i e W F ip ip' k x a w v:A.α)
    (o c:RowVals A)(H H':A.α→A.α)(V V':A.α→A.α→A.α)
    (hsrc:Eval M (fun j=>if j=0 then q0 else b0) (fun j=>if j=0 then E0 else R0) (staticFormula .decision))
    (hBits:RowBits A P wrappedRowsD (wrapParams A P q0 b0 E0 R0) (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) e)
    (hR:RankLocal3229 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) W)
    (hBody:Eval M (stepEnvI M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hx:ltP A x (coreCnt A P q0))(ha:ltP A a (num M 4))(hw:ltP A w (num M 3))(hv:ltP A v (num M 3))
    (hc:CoreRel A P (wrapParams A P q0 b0 E0 R0) x w v c)
    (hco:fromWrapped A o c.d=c)(hroute:Route A P (coreCnt A P q0) c.d o.d o.out)
    (hFrame:SFrame A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i (A.add (num M 67) x) ip W H V)
    (hIp:leP A ip (sc M n))(hInput:inputSymbolI M n ip a F)
    (hW:V (num M 0) (H (num M 0))=w)(hV:V (num M 1) (H (num M 1))=v)
    (hIMove:inputMoveI M ip ip' o.im (sc M n))
    (hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A o j))
    (hNew:∀j p,ltP A j (num M 2)→leP A p T→(p=H j→V' j p=dynWr A o j)∧(p≠H j→V' j p=V j p))
    (hk:leP A k T)(hOut:(M).bit (sOutLen M (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i k) W):
    let q:=wrapQ A P q0
    let b:=(M).length (A.succ q)
    SFrame A P q b n T (sc M i) o.d ip' W H' V'∧
    ((o.out=A.zero∧(M).bit (sOutLen M q b n T (sc M i) k) W)∨
      (o.out≠A.zero∧leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
        ((M).bit (sOutBit M q b n T (sc M i) k) W↔o.out=num M 2)))∧
    ∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
  dsimp
  let q:=wrapQ A P q0
  let b:=(M).length (A.succ q)
  let s:=A.add (num M 67) x
  let r:=sScanRow M s a w v
  have hs:ltP A s q:=add_lt_mono_left A C _ _ _ hx
  obtain ⟨_,_,_,_,_,hShapes,hSteps⟩:=(searchBody_exact A P q b n T e W F).mp hBody
  have hShape:=hShapes i (lt_le A _ _ ht)
  obtain ⟨hn,hi,hwk,ho⟩:=searchSelected A P q b n T i s ip a w v e W F H V hs hShape (hSteps i ht) hFrame hIp hInput hW hV
  obtain ⟨hd,hDest,hActs⟩:=corePackedCert3436 A P q0 b0 E0 R0 e W x a w v o c hsrc hBits hR hx ha hw hv hc hco hroute
  have hS:=sDestination A P q b n T i r e W o.d hR hd hn hDest
  have hAdv:=searchFrameAdvance A P q b n T i r e W s o.d ip ip' o.im
    H H' (dynWr A o) (dynMv A o) V V' hFrame hShape hS hi (hActs 2 (by decide)) hIMove hwk
    (dynWrCert3436 A P q b e r o hActs) (dynMvCert3436 A P q b e r o hActs) hHead hNew
  exact ⟨hAdv,outputAction_advance A P q b n T i r e W k o.out hShape.2.2.2 ho hk hOut (hActs 5 (by decide))⟩
#print axioms dynWrCert3436
#print axioms dynMvCert3436
#print axioms actualCoreStep3436
end ATG.PAResearch.D3436
