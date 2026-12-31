import FullWidth3394
namespace ATG.PAResearch.L3394
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346 ATG.PAResearch.L3386
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

include P in
theorem measureAllAt3394(raw:List Bool)(q b:Nat)(hq:6<q)
    (n T start W F k0:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTable:StdMeasure3378 raw q b)
    (hEnd:leP A (A.add start n) T)(hSize:leP A (A.succ n) T)
    (hk0:leP A k0 n)
    (hBase:MeasureCore3386 A P A.zero n (num M q) (num M b) T start W):
    MeasureCore3386 A P k0 n (num M q) (num M b) T start W:=by
  let ρ:=measureEnv3386 A n (num M q) (num M b) T start W
  have hb:feval E (Arithmetic.push A.zero ρ) measureD3386:=
    (measureExact3386 A P _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) measureD3386):
      feval E (Arithmetic.push (A.succ k) ρ) measureD3386:=by
    apply (measureExact3386 A P _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k n:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact measureAdvance3386 A P raw q b hq k n T start W F hTrace hTable hlt hi hSize
      ((measureExact3386 A P _ _ _ _ _ _ _).mp hp (lt_le A _ _ hlt))
  exact (measureExact3386 A P _ _ _ _ _ _ _).mp (expanded_induction A C measureD3386 ρ hb hs k0) hk0

include P in
theorem backAllAt3394(s q b n T start e W F exit k0:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hTable:LenBackTable3386 A P q b e W exit)
    (hStay:InputStayTable3394 A P q b e)
    (hq:ltP A (num M 6) q)(hEnd:leP A (A.add start s) T)
    (hSize:leP A (A.succ s) T)
    (hk0:leP A k0 s)
    (hBase:BackWidthCore3394 A P A.zero s q b n T start W):
    BackWidthCore3394 A P k0 s q b n T start W:=by
  let ρ:=restoreBaseEnv3346 A s q b n T start W
  have hb:feval E (Arithmetic.push A.zero ρ) backD3394:=
    (backExact3394 A P _ _ _ _ _ _ _ _).mpr (fun _=>hBase)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k ρ) backD3394):
      feval E (Arithmetic.push (A.succ k) ρ) backD3394:=by
    apply (backExact3394 A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k s:=(succ_le_lt A C _ _).mp hk
    have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
    exact backAdvance3394 A P k s q b n T start e W F exit hTrace hTable hStay hq hlt hi hSize
      ((backExact3394 A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  exact (backExact3394 A P _ _ _ _ _ _ _ _).mp (expanded_induction A C backD3394 ρ hb hs k0) hk0

#print axioms measureAllAt3394
#print axioms backAllAt3394
end ATG.PAResearch.L3394
