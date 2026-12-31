import FrozenExit3538
import TerminalChoice3261
import StageCap3543
namespace ATG.PAResearch.ROOT3543
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2573
open ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3277 ATG.PAResearch.L3293 ATG.PAResearch.L3321 ATG.PAResearch.L3338 ATG.PAResearch.L3261 ATG.PAResearch.L3253 ATG.PAResearch.L3538
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3519
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Extract the actual earliest positive terminal from a genuine
-- history containing a YES flag at any internally represented r.
-- A previous NO is impossible because terminal states freeze.
include P in
theorem firstYesFromFlag3543(q b n T e U F r:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e U F)
 (hr:leP A r T)
 (hYes:(M).bit (stateAtI M q b n T r q) U):
 ∃z V,leP A z r∧
  Eval M (stepEnvI M q b n z A.zero A.zero) (stringsI M e V F) (firstRecord true)∧
  CropAgreement3261 A P q b n T z U V:=by
 rcases leastFlag3261 A P q b n T e U F with h|⟨z,hz,hterm,hlive⟩
 · exact False.elim ((h r hr).1 hYes)
 · have hzr:leP A z r:=by
     by_contra hh
     have hlt:ltP A r z:=by
       rcases trichotomy A C r z with hlt|he|hlt
       · exact hlt
       · exact False.elim (hh (he ▸ le_refl A C r))
       · exact False.elim (hh (lt_le A _ _ hlt))
     exact (hlive r hlt).1 hYes
   have hpos:ltP A A.zero z:=by
     apply (strictPA3085 A P _ _).mp
     exact ⟨zero_le A C _,fun he=>hterm (he ▸ initialLive3261 A P q b n T e U F hTrace)⟩
   have hs:leP A q (sc M q):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
   have hqne:q≠sc M q:=by
     rw [scEq3005 A P]
     intro he
     have hh:=lt_self_succ A C q
     rw [←he] at hh
     exact lt_irrefl A C q hh
   unfold LiveAt3261 at hterm
   have hcases:(M).bit (stateAtI M q b n T z q) U∨(M).bit (stateAtI M q b n T z (sc M q)) U:=by tauto
   have hy:(M).bit (stateAtI M q b n T z q) U:=by
     rcases hcases with hy|hn
     · exact hy
     · obtain ⟨L,hL⟩:=hzr
       have htail:=terminalPersistsAll3538 A P q b n T z (sc M q) e U F L hTrace
         (by rwa [hL]) (le_refl A C _) hs hn
       rw [hL] at htail
       obtain ⟨_,_,hu⟩:=(hTrace.shape r hr).1
       exact False.elim (hqne (((hu q hs).mp hYes).trans (((hu (sc M q) (le_refl A C _)).mp htail).symm)))
   obtain ⟨V,hV,hcrop⟩:=cropRecord3261 A P q b n T z e U F true hz hpos hTrace hlive hy
   exact ⟨z,V,hzr,hV,hcrop⟩

include P in
theorem rawYesFromFlag3543(q b n T e U F r:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e U F)
 (hr:leP A r T)(hYes:(M).bit (stateAtI M q b n T r q) U):
 RawTerminal3321 A P true e F r:=by
 obtain ⟨z,V,hz,hV,_⟩:=firstYesFromFlag3543 A P _ _ _ _ _ _ _ _ hTrace hr hYes
 exact ⟨q,b,n,z,V,hz,hV⟩

#print axioms firstYesFromFlag3543
#print axioms rawYesFromFlag3543
end ATG.PAResearch.ROOT3543
