import CropShape3261
import StaticKeep3253
import StepAgreement3149
namespace ATG.PAResearch.L3261
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem headWithin3261(q b n T Z i U j p:A.α)(hi:leP A i Z)(hZ:leP A Z T)
    (hs:shapeI2997 M q b n T i U)(hj:ltP A j (num M 5))(hp:leP A p T)
    (hh:(M).bit (headAtI M q b n T i j p) U):leP A p Z:=by
  obtain ⟨k,hki,hkT,hhot⟩:=(hs.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
  have he:p=k:=(hhot p hp).mp hh
  exact he.symm ▸ le_trans A C _ _ _ hki hi

include P in
theorem cropRead3261(q b n T Z i j a U V:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi:leP A i Z)(hZ:leP A Z T)(hs:shapeI2997 M q b n T i U)(hj:ltP A j (num M 5)):
    readI M q b n T i j a U→ readI M q b n Z i j a V:=by
  rintro ⟨p,hp,hh,hpair⟩
  have hpZ:=headWithin3261 A P q b n T Z i U j p hi hZ hs hj hp hh
  exact ⟨p,hpZ,(h.head i j p hi hj hpZ).mp hh,(cropPair3261 A P q b n T Z U V i j p a h hi hj hpZ).mp hpair⟩

include P in
theorem cropWork3261(q b n T Z i r E U V:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi:leP A i Z)(hi':leP A (sc M i) Z)(hZ:leP A Z T)
    (hs:shapeI2997 M q b n T i U)(hs':shapeI2997 M q b n T (sc M i) U):
    workI M q b n T i r E U→workI M q b n Z i r E V:=by
  intro hw j hj hjlt
  obtain ⟨old,hold,hh,new,hnew,hh',wr,hwr,hwrb,mv,hmv,hmvb,hm,hu⟩:=hw j hj hjlt
  have hj':ltP A j (num M 5):=(strictPA3085 A P _ _).mp hjlt
  have ho:=headWithin3261 A P q b n T Z i U j old hi hZ hs hj' hold hh
  have hn:=headWithin3261 A P q b n T Z (sc M i) U j new hi' hZ hs' hj' hnew hh'
  refine ⟨old,ho,(h.head i j old hi hj' ho).mp hh,new,hn,(h.head _ j new hi' hj' hn).mp hh',wr,hwr,hwrb,mv,hmv,hmvb,hm,?_⟩
  intro p hp
  obtain ⟨hwr',hrest⟩:=hu p (le_trans A C _ _ _ hp hZ)
  refine ⟨fun he=>(cropPair3261 A P q b n T Z U V _ j p wr h hi' hj' hp).mp (hwr' he),?_⟩
  intro he
  obtain ⟨h0,h1⟩:=h.cell i j p hi hj' hp
  obtain ⟨h0',h1'⟩:=h.cell (sc M i) j p hi' hj' hp
  exact ⟨h0.symm.trans ((hrest he).1.trans h0'),h1.symm.trans ((hrest he).2.trans h1')⟩

include P in
theorem cropNextState3261(q b n T Z i r E U V:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi':leP A (sc M i) Z):
    nextStateI M q b n T i r E U→nextStateI M q b n Z i r E V:=by
  rintro ⟨s,hs,hbit,hrank⟩
  refine ⟨s,hs,(h.state _ s hi' hs).mp hbit,?_⟩
  intro j hj hlt
  exact (hrank j hj hlt).trans (h.rank _ (rankOffset3253 A P q b s j (by rw [←scEq3005 A P];exact hs) ((strictPA3085 A P _ _).mp hlt)))
include P in
theorem cropNextInput3261(q b n T Z i r old E U V:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi':leP A (sc M i) Z):
    nextInputI M q b n T i r old E U→nextInputI M q b n Z i r old E V:=by
  rintro ⟨a,ha,hb,p,hp,hbit,hm⟩
  exact ⟨a,ha,hb,p,hp,(h.input _ p hi' hp).mp hbit,hm⟩

include P in
theorem cropLiveStep3261(q b n T Z i s E F U V:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi:leP A i Z)(hi':leP A (sc M i) Z)(hZ:leP A Z T)
    (hs:shapeI2997 M q b n T i U)(hs':shapeI2997 M q b n T (sc M i) U):
    liveI M q b n T i s E U F→liveI M q b n Z i s E V F:=by
  rintro ⟨p,hp,hb,a,ha,hinput,w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,hread,hnext,hni,hwork⟩
  refine ⟨p,hp,(h.input i p hi hp).mp hb,a,ha,hinput,w0,hw0,w1,hw1,w2,hw2,w3,hw3,w4,hw4,?_,?_,?_,?_⟩
  · rcases hread with ⟨r0,r1,r2,r3,r4⟩
    have jbound(k:Nat)(hk:k<5):ltP A (num M k) (num M 5):=by
      rw [numSucc2973 A P 4];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    exact ⟨cropRead3261 A P q b n T Z i _ _ U V h hi hZ hs (jbound 0 (by decide)) r0,
      cropRead3261 A P q b n T Z i _ _ U V h hi hZ hs (jbound 1 (by decide)) r1,
      cropRead3261 A P q b n T Z i _ _ U V h hi hZ hs (jbound 2 (by decide)) r2,
      cropRead3261 A P q b n T Z i _ _ U V h hi hZ hs (jbound 3 (by decide)) r3,
      cropRead3261 A P q b n T Z i _ _ U V h hi hZ hs (jbound 4 (by decide)) r4⟩
  · exact cropNextState3261 A P q b _ _ _ _ _ _ _ _ h hi' hnext
  · exact cropNextInput3261 A P q b _ _ _ _ _ _ _ _ _ h hi' hni
  · exact cropWork3261 A P q b _ _ _ _ _ _ _ _ h hi hi' hZ hs hs' hwork

include P in
theorem cropStep3261(q b n T Z i e F U V:A.α)(h:CropAgreement3261 A P q b n T Z U V)
    (hi:ltP A i Z)(hZ:leP A Z T)(hs:shapeI2997 M q b n T i U)
    (hs':shapeI2997 M q b n T (sc M i) U)(hlive:(¬(M).bit (stateAtI M q b n T i q) U∧¬(M).bit (stateAtI M q b n T i (sc M q)) U))
    (hstep:Eval M (stepEnvI M q b n T i A.zero) (stringsI M e U F) (dynStep .decision (free 4) 0)):
    Eval M (stepEnvI M q b n Z i A.zero) (stringsI M e V F) (dynStep .decision (free 4) 0):=by
  have h0:leP A i Z:=lt_le A _ _ hi
  have h1:leP A (sc M i) Z:=by rw [scEq3005 A P];exact (succ_le_lt A C _ _).mpr hi
  obtain ⟨s,hsb,hstate,hgo,hfreeze⟩:=(dynStepExact M q b n T i e U F).mp hstep
  have hlt:ltP A s q:=by
    by_contra hn
    have hqs:=not_lt_le A C _ _ hn
    have he:leP A s (A.succ q):=by rw [←scEq3005 A P];exact hsb
    rcases (le_lt_or_eq A C _ _).mp he with hlt'|he'
    · have hsq:leP A s q:=(lt_succ_le A C _ _).mp hlt'
      have heq:s=q:=le_antisymm A C _ _ hsq hqs
      exact hlive.1 (heq ▸ hstate)
    · have heq:s=sc M q:=by rw [scEq3005 A P];exact he'
      exact hlive.2 (heq ▸ hstate)
  apply (dynStepExact M q b n Z i e V F).mpr
  exact ⟨s,hsb,(h.state i s h0 hsb).mp hstate,
    fun ht=>cropLiveStep3261 A P q b n T Z i s e F U V h h0 h1 hZ hs hs' (hgo ht),
    fun ht=>False.elim (lt_not_le A C _ _ hlt ht)⟩
#print axioms headWithin3261
#print axioms cropRead3261
#print axioms cropWork3261
#print axioms cropNextState3261
#print axioms cropNextInput3261
#print axioms cropLiveStep3261
#print axioms cropStep3261
end ATG.PAResearch.L3261
