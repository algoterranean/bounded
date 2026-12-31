import SourceAction3619
import SearchFrame3387
import ReadScan3237
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3269 ATG.PAResearch.L3362 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3619 ATG.PAResearch.ROOT3407
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1800000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def sourceAct3627(q b e r:A.α)(j:Nat):Nat:=2*actionHi3603 A P q b e r j+actionLo3603 A P q b e r j
include P in
theorem sourceActBound3627(q b e R r:A.α)(j:Nat)(hRows:SearchCodeRows3407 A P q b e R)
 (hr:ltP A r (A.mul q (num M 36)))(hj:j<6):
 sourceAct3627 A P q b e r j≤2:=(actualActionValue3619 A P q b e R r j hRows hr hj).1
include P in
theorem sourceActUnique3627(q b e R r v:A.α)(j:Nat)(hRows:SearchCodeRows3407 A P q b e R)
 (hr:ltP A r (A.mul q (num M 36)))(hj:j<6)(hv:pairAtI M e (sAction M q b r (num M j)) v):
 v=num M (sourceAct3627 A P q b e r j):=(actualActionValue3619 A P q b e R r j hRows hr hj).2.2 v hv
include P in
theorem sourceInputMotion3627(q b n T i r e W F R ip:A.α)
 (hRows:SearchCodeRows3407 A P q b e R)(hr:ltP A r (A.mul q (num M 36)))
 (hNext:sNextInput M q b n T i r ip e W):
 ∃ip' a':A.α,leP A ip' (sc M n)∧
  (M).bit (sInputAt M q b n T (sc M i) ip') W∧
  inputMoveI M ip ip' (num M (sourceAct3627 A P q b e r 2)) (sc M n)∧
  leP A a' (num M 3)∧inputSymbolI M n ip' a' F:=by
 obtain ⟨a,ha,hA,ip',hip,hbit,hm⟩:=hNext
 have he:=sourceActUnique3627 A P q b e R r a 2 hRows hr (by decide) hA
 rw [he] at hm
 obtain ⟨a',ha',hs⟩:=inputSymbolTotal3237 A P n ip' F (by simpa [scEq3005 A P] using hip)
 exact ⟨ip',a',hip,hbit,hm,ha',hs⟩

include P in
theorem sourceWorkMotion3627(q b n T i r e W R old:A.α)(j:Nat)
 (hRows:SearchCodeRows3407 A P q b e R)(hr:ltP A r (A.mul q (num M 36)))
 (hShape:sShape M q b n T i W)(hj:j<2)(hOld:leP A old T)
 (hBit:(M).bit (sHeadAt M q b n T i (num M j) old) W)
 (hNext:sNextWork M q b n T i r e W):
 ∃new,leP A new T∧(M).bit (sHeadAt M q b n T (sc M i) (num M j) new) W∧
  moveI M old new (num M (sourceAct3627 A P q b e r (3+j)))∧
  sWorkUpdate M q b n T i (num M j) old (num M (sourceAct3627 A P q b e r j)) W:=by
 have hj':ltP A (num M j) (num M 2):=numLt3362 A P j 2 hj
 have hle:=lt_le A _ _ hj'
 have hlt:ltI M (num M j) (num M 2):=(strictPA3085 A P _ _).mpr hj'
 obtain ⟨old',ho,hO,new,hn,hN,wr,hwr,hW,mv,hmv,hM,hm,hU⟩:=hNext (num M j) hle hlt
 obtain ⟨h,_,_,hUni⟩:=(hShape.2.2.1 (num M j) hle hlt).1
 have he:old'=old:=((hUni old' ho).mp hO).trans ((hUni old hOld).mp hBit).symm
 subst old'
 have hwr':=sourceActUnique3627 A P q b e R r wr j hRows hr (by omega) hW
 have hAddr:(M).add (sc M (num M 2)) (num M j)=num M (3+j):=by
   rw [scEq3005 A P,←numSucc2973 A P 2]
   change A.add (num M 3) (num M j)=num M (3+j)
   exact (numAdd2973 A P 3 j).symm
 rw [hAddr] at hM
 have hmv':=sourceActUnique3627 A P q b e R r mv (3+j) hRows hr (by omega) hM
 rw [hwr'] at hU;rw [hmv'] at hm
 exact ⟨new,hn,hN,hm,hU⟩

include P in
theorem sourceOutMotion3627(q b n T i r e W R old:A.α)
 (hRows:SearchCodeRows3407 A P q b e R)(hr:ltP A r (A.mul q (num M 36)))
 (hShape:sOutputShape M q b n T i W)(ho:leP A old T)
 (hBit:(M).bit (sOutLen M q b n T i old) W)
 (hNext:sNextOut M q b n T i r e W):
 ∃new,leP A new T∧(M).bit (sOutLen M q b n T (sc M i) new) W∧
 ((sourceAct3627 A P q b e r 5=0∧new=old)∨
  (0<sourceAct3627 A P q b e r 5∧new=sc M old∧
    ((M).bit (sOutBit M q b n T (sc M i) old) W↔sourceAct3627 A P q b e r 5=2)))∧
 ∀j,leP A j T→ltI M j old→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W):=by
 obtain ⟨old',ho',hO,new,hn,hN,act,ha,hA,hMove,hPre⟩:=hNext
 obtain ⟨l,_,_,hU,_⟩:=hShape
 have he:old'=old:=((hU old' ho').mp hO).trans ((hU old ho).mp hBit).symm
 subst old'
 have eqA:=sourceActUnique3627 A P q b e R r act 5 hRows hr (by decide) hA
 rw [eqA] at hMove
 refine ⟨new,hn,hN,?_,hPre⟩
 rcases hMove with ⟨hz,he⟩|⟨hz,he,hv⟩
 · have zz:sourceAct3627 A P q b e r 5=0:=numInj2981 A P hz
   exact Or.inl ⟨zz,he⟩
 · have hn':0<sourceAct3627 A P q b e r 5:=by
     by_contra h
     have h0:sourceAct3627 A P q b e r 5=0:=by omega
     apply hz
     rw [h0]
     rfl
   exact Or.inr ⟨hn',he, hv.trans ⟨fun h=>numInj2981 A P h,fun h=>congrArg (num M) h⟩⟩
#print axioms sourceActBound3627
#print axioms sourceActUnique3627
#print axioms sourceInputMotion3627
#print axioms sourceWorkMotion3627
#print axioms sourceOutMotion3627
end ATG.PAResearch.Z3627
