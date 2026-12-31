import OutputPrefixSyntax3463
import SearchBody3379
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

def prefixRunEnv3463(q b n T start out W d:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>out|6=>W|_=>d
def prefixRunD3463:DFormula:=
 .imp (dle (.var 0) (.var 8))
  (prefixD3463 (.var 1) (.var 2) (.var 3) (.var 4) (.add (.var 5) (.var 0)) (.var 5) (.var 6) (.var 7))
include P in
theorem prefixRunExact3463(q b n T start out W d i:A.α):
 feval E (Arithmetic.push i (prefixRunEnv3463 A q b n T start out W d)) prefixRunD3463↔
 (leP A i d→OutputPrefix3463 A P q b n T (A.add start i) start out W):=by
 unfold prefixRunD3463
 change (feval E _ (dle _ _)→feval E _ (prefixD3463 _ _ _ _ _ _ _ _))↔_
 rw [Arithmetic.dle_eval E H,prefixDExact3463 A P]
 rfl

-- Arbitrary internal history interval, live OR frozen, with no supplied
-- intermediate output lengths. The actual length can grow; all previous
-- physical output bits remain exactly represented throughout the interval.
include P in
theorem outputPrefixAll3463(q b n T start out W d e F:A.α)
 (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
 (hEnd:leP A (A.add start d) T)
 (hOut:leP A out T)(hbit:(M).bit (sOutLen M q b n T start out) W):
 ∀i,leP A i d→OutputPrefix3463 A P q b n T (A.add start i) start out W:=by
 let η:=prefixRunEnv3463 A q b n T start out W d
 obtain ⟨_,_,_,_,_,hShapes,hSteps⟩:=(searchBody_exact A P q b n T e W F).mp hBody
 have hb:feval E (Arithmetic.push A.zero η) prefixRunD3463:=
   (prefixRunExact3463 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by
     rw [(C).add0]
     exact ⟨out,le_refl A C _,hOut,hbit,fun _ _=>Iff.rfl⟩)
 have hs(i:A.α)(hp:feval E (Arithmetic.push i η) prefixRunD3463):
   feval E (Arithmetic.push (A.succ i) η) prefixRunD3463:=by
   apply (prefixRunExact3463 A P _ _ _ _ _ _ _ _ _).mpr
   intro hid
   have hi:ltP A i d:=(succ_le_lt A C _ _).mp hid
   have ht:ltP A (A.add start i) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hi) hEnd
   obtain ⟨l,hlo,hlT,hlBit,hprev⟩:=(prefixRunExact3463 A P _ _ _ _ _ _ _ _ _).mp hp (lt_le A _ _ hi)
   obtain ⟨l',hl',hl'T,hl'Bit,hnext⟩:=outputStep3463 A P q b n T (A.add start i) e W F l
       (hShapes _ (lt_le A _ _ ht)) (hSteps _ ht) hlT hlBit
   refine ⟨l',le_trans A C _ _ _ hlo hl',hl'T,?_,?_⟩
   · simpa only [(C).addS,scEq3005 A P] using hl'Bit
   · intro j hj
     have hjl:ltP A j l:=lt_le_trans A C _ _ _ hj hlo
     simpa only [(C).addS,scEq3005 A P] using (hprev j hj).trans (hnext j hjl)
 intro i hi
 exact (prefixRunExact3463 A P _ _ _ _ _ _ _ _ _).mp (expanded_induction A C prefixRunD3463 η hb hs i) hi
include P in
theorem outputPrefixEnd3463(q b n T start out W d e F:A.α)
 (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
 (hEnd:leP A (A.add start d) T)
 (hOut:leP A out T)(hbit:(M).bit (sOutLen M q b n T start out) W):
 OutputPrefix3463 A P q b n T (A.add start d) start out W:=
 outputPrefixAll3463 A P q b n T start out W d e F hBody hEnd hOut hbit d (le_refl A C _)
#print axioms prefixRunExact3463
#print axioms outputPrefixAll3463
#print axioms outputPrefixEnd3463
end ATG.PAResearch.ROOT3463
