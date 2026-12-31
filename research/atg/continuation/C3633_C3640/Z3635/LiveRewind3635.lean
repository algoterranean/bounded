import RewindGeometry3635
import SourceOutFrame3627
import ReadScan3237
namespace ATG.PAResearch.Z3635
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.L3253 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3523 ATG.PAResearch.Z3531 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603 ATG.PAResearch.Z3611 ATG.PAResearch.Z3627
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (beta)
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def rewindTime3635(start off:A.α):A.α:=A.succ (A.add (A.succ start) off)
include P in
theorem actualLiveRewind3635(raw:List Bool)
 (n T start ip W F L p off:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hf:Frame3378 A P (num M 2202) (num M 12) n T start (num M 1190) ip W H V)
 (hip:leP A ip (sc M n))(hH:H (num M 3)=A.succ off)(hOff:leP A off L)
 (hCode:PhysicalExpandedBits3587 A P V L p)(hLeft:V (num M 3) A.zero=num M 2)(hRight:V (num M 3) (A.succ L)=num M 2)
 (hPay:leP A (rewindTime3635 A start off) T)(hRows:rewRows3611 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (rewindTime3635 A start off) (num M 182) ip W
  (atHead3555 A P H 3 A.zero) V:=by
 obtain ⟨a,ha,hIn⟩:=inputSymbolTotal3237 A P n ip F (by simpa [scEq3005 A P] using hip)
 obtain ⟨a0,ha0,he⟩:=finiteIndex2973 A P a 3 ha
 subst a
 obtain ⟨u,hu,hCur⟩:=expandedCurrent3635 A P V L p off hCode hRight hOff
 exact actualRewindCode3611 A P raw a0 u n T start ip W F off H V hTrace hf ha0 hu hIn hip hH hCur
   (fun h hp hh=>expandedBinary3635 A P V L p h hCode hp (le_trans A C _ _ _ hh hOff)) hLeft hPay hRows

include P in
theorem rewindSourceFrame3635(q b n U i N ip J:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hSrc:SFrame A P q b n U i N ip J H V):
 SFrame A P q b n U i N ip J (atHead3555 A P H 3 A.zero) V:=by
 refine ⟨hSrc.1,hSrc.2.1,?_⟩
 intro j hj
 obtain ⟨k,hk,hj'⟩:=finiteIndex2973 A P j 2 (lt_le A _ _ hj)
 have hlt:k<2:=by
   by_contra h
   have he:k=2:=by omega
   subst k;rw [hj'] at hj;exact lt_irrefl A C _ hj
 subst j
 have hn:num M k≠num M 3:=by intro h;have he:=numInj2981 A P h;omega
 simpa [atHead3555,hn] using hSrc.2.2 (num M k) hj

#print axioms actualLiveRewind3635
#print axioms rewindSourceFrame3635
end ATG.PAResearch.Z3635
