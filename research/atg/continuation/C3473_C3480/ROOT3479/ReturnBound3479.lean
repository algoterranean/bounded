import GlobalBudget3479
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Candidate exact state24→13 elapsed arithmetic; the physical linkage
-- is deliberately separate from this bound lemma.
noncomputable def flipElapsed3479(K c:A.α):A.α :=
 A.add (A.mul K (num M 2)) (A.add (A.mul c (num M 6)) (num M 33))

noncomputable def flipCap3479(K₀ mx:A.α):A.α :=
 flipElapsed3479 A P (queryCap3479 A P K₀ mx mx) mx

include P in
theorem flipCapBound3479(K K₀ mx r:A.α)
 (hr:ltP A r mx)(hK:leP A K (queryCap3479 A P K₀ mx r)):
 leP A (flipElapsed3479 A P K (A.succ r)) (flipCap3479 A P K₀ mx):=by
 unfold flipCap3479 flipElapsed3479
 exact addMono3479 A P _ _ _ _
   (mulMonoRight3479 A P _ _ _ (queryCapUniform3479 A P _ _ _ _ (lt_le A _ _ hr) hK))
   (addMono3479 A P _ _ _ _
    (mulMonoRight3479 A P _ _ _ ((succ_le_lt A C _ _).mpr hr)) (le_refl A C _))

-- Conditional potential step after a completed actual core and the full
-- positive-return wrapper, provided exact elapsed of that return is shown.
include P in
theorem flipPotential3479(start base coreSpent coreCap K K₀ mx r d:A.α)
 (hr:ltP A r mx)(hg:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hK:leP A K (queryCap3479 A P K₀ mx r))
 (hs:leP A start (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx)
   (A.add coreCap (flipCap3479 A P K₀ mx))) r)))
 (hc:leP A coreSpent coreCap):
 leP A (A.add (roundUnitCallTime A P start mx r d K)
   (A.add coreSpent (flipElapsed3479 A P K (A.succ r))))
 (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx)
   (A.add coreCap (flipCap3479 A P K₀ mx))) (A.succ r))):=by
 exact totalPotentialStep3479 A P _ _ _ _ _ _ _ _ _ hr hg hK hs
   (addMono3479 A P _ _ _ _ hc (flipCapBound3479 A P K K₀ mx r hr hK))

#print axioms flipCapBound3479
#print axioms flipPotential3479
end ATG.PAResearch.ROOT3479
