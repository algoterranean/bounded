import Shape2997
import ReadScan3237
import ActionUnique3269
namespace ATG.PAResearch.D3452
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3269
open ATG.TwoSorted
set_option maxHeartbeats 4000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem originalReadUnique3452(q b n T i W j x y:A.α)
    (hshape:shapeI2997 M q b n T i W)(hj:ltP A j (num M 5))
    (hx:readI M q b n T i j x W)(hy:readI M q b n T i j y W):x=y:=by
  obtain ⟨p,hp,hpb,hpa⟩:=hx
  obtain ⟨p',hp',hp'b,hpa'⟩:=hy
  obtain ⟨⟨r,_,_,hhead⟩,_⟩:=hshape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)
  have he:p=p':=((hhead p hp).mp hpb).trans ((hhead p' hp').mp hp'b).symm
  subst p'
  exact pairUnique3229 A P W _ _ _ hpa hpa'

-- Exact selected original five-work step, for represented genuine shape
-- and actual original stepI. The only possible row is selected by source
-- state/input and five trits reconstructed from the compiled packed grid.
include P in
theorem selectedOriginal3452(q b n T i W E F s h a w0 w1 w2 w3 w4:A.α)
    (hshape:shapeI2997 M q b n T i W)(hstep:stepI M q b n T i E W F)
    (hs:ltP A s q)(hsb:(M).bit (stateAtI M q b n T i s) W)
    (hh:leP A h (sc M n))(hhb:(M).bit (inputAtI M q b n T i h) W)
    (ha:inputSymbolI M n h a F)
    (hr0:readI M q b n T i (num M 0) w0 W)
    (hr1:readI M q b n T i (num M 1) w1 W)
    (hr2:readI M q b n T i (num M 2) w2 W)
    (hr3:readI M q b n T i (num M 3) w3 W)
    (hr4:readI M q b n T i (num M 4) w4 W):
    let r:=scanRowI M s a w0 w1 w2 w3 w4
    nextStateI M q b n T i r E W ∧ nextInputI M q b n T i r h E W ∧ workI M q b n T i r E W:=by
  obtain ⟨s0,hs0,hs0b,hl,_⟩:=hstep
  obtain ⟨st,_,hu⟩:=hshape.1
  have hsb':leP A s (sc M q):=by rw [scEq3005 A P];exact le_trans A C _ _ _ (lt_le A _ _ hs) (lt_le A _ _ (lt_self_succ A C _))
  have he:s0=s:=((hu s0 hs0).mp hs0b).trans ((hu s hsb').mp hsb).symm
  subst s0
  obtain ⟨h0,hh0,hh0b,a0,_,ha0,v0,_,v1,_,v2,_,v3,_,v4,_,hread,hnext,hmove,hwork⟩:=hl ((strictPA3085 A P _ _).mpr hs)
  obtain ⟨ip,_,huh⟩:=hshape.2.1
  have he:h0=h:=((huh h0 hh0).mp hh0b).trans ((huh h hh).mp hhb).symm
  subst h0
  have he:a0=a:=inputSymbolUnique3269 A P n h a0 a F ha0 ha
  subst a0
  have jb(j:Nat)(hj:j<5):ltP A (num M j) (num M 5):=by
    rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  obtain ⟨r0,r1,r2,r3,r4⟩:=hread
  have e0:=originalReadUnique3452 A P q b n T i W (num M 0) v0 w0 hshape (jb 0 (by decide)) r0 hr0
  have e1:=originalReadUnique3452 A P q b n T i W (num M 1) v1 w1 hshape (jb 1 (by decide)) r1 hr1
  have e2:=originalReadUnique3452 A P q b n T i W (num M 2) v2 w2 hshape (jb 2 (by decide)) r2 hr2
  have e3:=originalReadUnique3452 A P q b n T i W (num M 3) v3 w3 hshape (jb 3 (by decide)) r3 hr3
  have e4:=originalReadUnique3452 A P q b n T i W (num M 4) v4 w4 hshape (jb 4 (by decide)) r4 hr4
  subst v0;subst v1;subst v2;subst v3;subst v4
  exact ⟨hnext,hmove,hwork⟩
#print axioms originalReadUnique3452
#print axioms selectedOriginal3452
end ATG.PAResearch.D3452
