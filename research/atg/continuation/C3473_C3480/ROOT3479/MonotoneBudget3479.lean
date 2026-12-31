import PaidRound3479
namespace ATG.PAResearch.ROOT3479
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3431
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem mulMono3479(a b c d:A.α)(ha:leP A a b)(hc:leP A c d):
 leP A (A.mul a c) (A.mul b d):=by
 exact le_trans A C _ _ _ (mulMonoRight3479 A P a b c ha) (mul_mono_left A C c d b hc)

include P in
theorem capMono3479(a b:A.α)(h:leP A a b):
 leP A (unitCap3479 A P a) (unitCap3479 A P b):=by
 unfold unitCap3479
 exact addMono3479 A P _ _ _ _ (mul_mono_left A C a b _ h) (le_refl A C _)

include P in
theorem queryMono3479(k l a b r s:A.α)(hk:leP A k l)(ha:leP A a b)(hr:leP A r s):
 leP A (queryCap3479 A P k a r) (queryCap3479 A P l b s):=by
 unfold queryCap3479
 exact addMono3479 A P _ _ _ _ hk (mulMono3479 A P _ _ _ _ (capMono3479 A P a b ha) hr)

include P in
theorem wrapperMono3479(k l a b:A.α)(hk:leP A k l)(ha:leP A a b):
 leP A (wrapperCap3479 A P k a) (wrapperCap3479 A P l b):=by
 unfold wrapperCap3479
 exact addMono3479 A P _ _ _ _ (mulMonoRight3479 A P a b _ ha)
   (addMono3479 A P _ _ _ _
    (mulMonoRight3479 A P _ _ _ (queryMono3479 A P k l a b a b hk ha ha))
    (addMono3479 A P _ _ _ _ (mulMonoRight3479 A P _ _ _ ha) (le_refl A C _)))

include P in
theorem tapeMono3479(k l a b:A.α)(hk:leP A k l)(ha:leP A a b):
 leP A (tapeCap3479 A P k a) (tapeCap3479 A P l b):=by
 unfold tapeCap3479 queryBase3431
 have hh:leP A (A.succ a) (A.succ b):=by
   obtain ⟨d,hd⟩:=ha
   exact ⟨d,by rw [succ_add A C,hd]⟩
 have hh':leP A (A.succ (A.succ a)) (A.succ (A.succ b)):=by
   obtain ⟨d,hd⟩:=hh
   exact ⟨d,by rw [succ_add A C,hd]⟩
 exact addMono3479 A P _ _ _ _ hh' (queryMono3479 A P k l a b a b hk ha ha)

#print axioms mulMono3479
#print axioms capMono3479
#print axioms queryMono3479
#print axioms wrapperMono3479
#print axioms tapeMono3479
end ATG.PAResearch.ROOT3479
