import LiveUnique3269
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
include P in
theorem liveState3269(q b n T i s W:A.α)
    (hs:leP A s (sc M q))(hb:(M).bit (stateAtI M q b n T i s) W)
    (hl:LiveAt3261 A P q b n T W i):ltP A s q:=by
  by_contra hn
  have hq:=not_lt_le A C _ _ hn
  rw [scEq3005 A P] at hs
  rcases (le_lt_or_eq A C _ _).mp hs with hs'|hs'
  · have he:s=q:=le_antisymm A C _ _ ((lt_succ_le A C _ _).mp hs') hq
    exact hl.1 (he ▸ hb)
  · have he:s=sc M q:=by rw [scEq3005 A P];exact hs'
    exact hl.2 (he ▸ hb)
include P in
theorem stepLiveUnique3269(q b n T Z i e W V F:A.α)
    (h:RowEqual3269 A P q b n T Z i W V)(hi:ltP A i Z)(hz:leP A Z T)
    (hW:PrefixGood3253 A P q b n T T e W F)(hV:PrefixGood3253 A P q b n Z Z e V F)
    (hl:LiveAt3261 A P q b n Z V i):
    RowEqual3269 A P q b n T Z (sc M i) W V:=by
  obtain ⟨s,hs,hb,hgo,_⟩:=(dynStepExact M q b n T i e W F).mp (hW.step i (lt_le_trans A C _ _ _ hi hz))
  obtain ⟨t,ht,hbt,hgot,_⟩:=(dynStepExact M q b n Z i e V F).mp (hV.step i hi)
  obtain ⟨x,hx,hxb⟩:=(hV.shape i (lt_le A _ _ hi)).1
  have he:s=t:=((hxb s hs).mp ((h.state s hs).mp hb)).trans ((hxb t ht).mp hbt).symm
  subst t
  have hs':=liveState3269 A P q b n Z i s V hs hbt hl
  exact liveUnique3269 A P q b n T Z i s e W V F h hi hz hs' hW hV
    (hgo ((strictPA3085 A P _ _).mpr hs')) (hgot ((strictPA3085 A P _ _).mpr hs'))
#print axioms liveState3269
#print axioms stepLiveUnique3269
end ATG.PAResearch.L3269
