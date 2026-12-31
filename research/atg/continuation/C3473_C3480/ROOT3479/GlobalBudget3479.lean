import FinalBudget3479
import MonotoneBudget3479
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.ROOT3471 ATG.PAResearch.ROOT3431
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem finalBudgetMono3479(base base' k k' mx mx' other other':A.α)
 (hb:leP A base base')(hk:leP A k k')(hm:leP A mx mx')(ho:leP A other other'):
 leP A (finalBudget3479 A P base k mx other) (finalBudget3479 A P base' k' mx' other'):=by
 unfold finalBudget3479
 exact addMono3479 A P _ _ _ _
   (addMono3479 A P _ _ _ _ hb
     (mulMono3479 A P _ _ _ _ (addMono3479 A P _ _ _ _
       (wrapperMono3479 A P k k' mx mx' hk hm) ho) hm))
   (addMono3479 A P _ _ _ _ (mulMonoRight3479 A P _ _ _ hm) (le_refl A C _))

-- Full global horizon covers a local wrapper and any following phase
-- whose actual elapsed cost is supplied and lies in the declared bound.
include P in
theorem globalCallFits3479(start base spent other K K₀ mx r d T:A.α)
 (hr:ltP A r mx)(hg:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hK:leP A K (queryCap3479 A P K₀ mx r))
 (hs:leP A start (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) other) r)))
 (hc:leP A spent other)(hT:leP A (finalBudget3479 A P base K₀ mx other) T):
 leP A (A.add (roundUnitCallTime A P start mx r d K) spent) T:=by
 have hStep:=totalPotentialStep3479 A P start base spent other K K₀ mx r d hr hg hK hs hc
 have hMono:=add_mono_left A C _ _ base
   (mul_mono_left A C (A.succ r) mx (A.add (wrapperCap3479 A P K₀ mx) other)
    ((succ_le_lt A C _ _).mpr hr))
 have hFin:leP A (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) other) mx))
   (finalBudget3479 A P base K₀ mx other):=add_ge_left A _ _
 exact le_trans A C _ _ _ hStep (le_trans A C _ _ _ hMono (le_trans A C _ _ _ hFin hT))

-- In particular the actual local wrapper bound used as horizon payment
-- needs no separately chosen bound once the global potential is supplied.
include P in
theorem globalWrapFits3479(start base other K K₀ mx r d T:A.α)
 (hr:ltP A r mx)(hg:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hK:leP A K (queryCap3479 A P K₀ mx r))
 (hs:leP A start (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) other) r)))
 (hT:leP A (finalBudget3479 A P base K₀ mx other) T):
 leP A (roundUnitCallTime A P start mx r d K) T:=by
 have h:=globalCallFits3479 A P start base A.zero other K K₀ mx r d T hr hg hK hs (zero_le A C _) hT
 rwa [(C).add0] at h

#print axioms finalBudgetMono3479
#print axioms globalCallFits3479
#print axioms globalWrapFits3479
end ATG.PAResearch.ROOT3479
