import RoundUnitTime3471
import UnitPattern3459
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3457 ATG.PAResearch.A3465
open ATG.PAResearch.Z3459 ATG.PAResearch.ROOT3471
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem addMono3479(a b c d:A.α)(h₁:leP A a b)(h₂:leP A c d):
 leP A (A.add a c) (A.add b d):=by
 have h:=add_mono_left A C a b c h₁
 rw [add_comm A C c a,add_comm A C c b] at h
 exact le_trans A C _ _ _ h (add_mono_left A C c d b h₂)

include P in
theorem mulMonoRight3479(a b c:A.α)(h:leP A a b):
 leP A (A.mul a c) (A.mul b c):=by
 rw [mul_comm A C a c,mul_comm A C b c]
 exact mul_mono_left A C a b c h

noncomputable def unitCap3479(mx:A.α):A.α :=
 A.add (A.mul (num M 3) mx) (num M 12)

noncomputable def queryCap3479(K₀ mx r:A.α):A.α :=
 A.add K₀ (A.mul (unitCap3479 A P mx) r)

noncomputable def wrapperCap3479(K₀ mx:A.α):A.α :=
 A.add (A.mul mx (num M 2))
 (A.add (A.mul (queryCap3479 A P K₀ mx mx) (num M 2))
 (A.add (A.mul mx (num M 9)) (num M 35)))

-- Uniform arithmetic majorant for each genuinely appended signed unit.
include P in
theorem unitCapBound3479(v mx:A.α)(hv:ltP A v mx):
 leP A (unitLength3459 A P v) (unitCap3479 A P mx):=by
 rw [unitLengthStrokes3459 A P]
 unfold unitCap3479
 exact addMono3479 A P _ _ _ _
   (mul_mono_left A C _ _ _ ((succ_le_lt A C _ _).mpr hv)) (le_refl A C _)

include P in
theorem queryCapStep3479(K K₀ mx r:A.α)
 (hK:leP A K (queryCap3479 A P K₀ mx r))(hr:ltP A r mx):
 leP A (A.add K (unitLength3459 A P r)) (queryCap3479 A P K₀ mx (A.succ r)):=by
 have h:=addMono3479 A P _ _ _ _ hK (unitCapBound3479 A P r mx hr)
 unfold queryCap3479 at h ⊢
 rw [(C).mulS,←add_assoc A C]
 exact h

include P in
theorem queryCapUniform3479(K K₀ mx r:A.α)
 (hr:leP A r mx)(hK:leP A K (queryCap3479 A P K₀ mx r)):
 leP A K (queryCap3479 A P K₀ mx mx):=by
 exact le_trans A C _ _ _ hK (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ hr))

-- Paid wrapper cost, excluding actual source-core execution.
include P in
theorem wrapperCallBound3479(start K K₀ mx r d:A.α)
 (hr:ltP A r mx)(hg:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hK:leP A K (queryCap3479 A P K₀ mx r)):
 leP A (roundUnitCallTime A P start mx r d K) (A.add start (wrapperCap3479 A P K₀ mx)):=by
 rw [roundUnitCallTimeExact3471 A P _ _ _ _ _ hg]
 unfold wrapperCap3479
 apply add_mono_left A C
 apply add_mono_left A C
 apply addMono3479 A P
 · exact mulMonoRight3479 A P _ _ _ (queryCapUniform3479 A P K K₀ mx r (lt_le A _ _ hr) hK)
 · exact addMono3479 A P _ _ _ _ (mulMonoRight3479 A P _ _ _ ((succ_le_lt A C _ _).mpr hr)) (le_refl A C _)

-- Explicit potential step, permitting any actual source-core elapsed delta.
-- Assumes a per-round core cost bound; does not assert its existence.
include P in
theorem totalPotentialStep3479(start base spent coreCost K K₀ mx r d:A.α)
 (hr:ltP A r mx)(hg:A.add (A.succ (A.succ r)) d=A.succ mx)
 (hK:leP A K (queryCap3479 A P K₀ mx r))
 (hs:leP A start (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) coreCost) r)))
 (hc:leP A spent coreCost):
 leP A (A.add (roundUnitCallTime A P start mx r d K) spent)
   (A.add base (A.mul (A.add (wrapperCap3479 A P K₀ mx) coreCost) (A.succ r))):=by
 have hW:=wrapperCallBound3479 A P start K K₀ mx r d hr hg hK
 have hWS:=addMono3479 A P _ _ _ _ hW hc
 have hh:=addMono3479 A P _ _ coreCost coreCost (addMono3479 A P _ _ (wrapperCap3479 A P K₀ mx) (wrapperCap3479 A P K₀ mx) hs (le_refl A C _)) (le_refl A C _)
 apply le_trans A C _ _ _ hWS
 rw [(C).mulS,←add_assoc A C,←add_assoc A C]
 exact hh

#print axioms addMono3479
#print axioms mulMonoRight3479
#print axioms unitCapBound3479
#print axioms queryCapStep3479
#print axioms queryCapUniform3479
#print axioms wrapperCallBound3479
#print axioms totalPotentialStep3479
end ATG.PAResearch.ROOT3479
