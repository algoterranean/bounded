import FrameLive3181
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

include P in
theorem frameGood3181(n T x W i h s p cur:A.α)(hs:ltP A s q)(hh:leP A h (A.succ n))
    (hp:leP A p i)(hit:leP A i T)(hn:leP A n T)
    (fr:RowFrame3021 A P q b n T x W i h s p cur):
    shapeI2997 M q b n T i W∧LiveRow3181 A P n T i W:=by
  have hpt:=le_trans A C _ _ _ hp hit
  exact ⟨frameShape3021 A P q b n T x W h s i p cur
    (lt_le A _ _ (lt_trans A C _ _ _ hs (lt_self_succ A C _))) hh hp hpt hn fr,
    frameLive3181 A P n T x W i h s p cur hs hh hpt fr⟩

include P in
theorem carryGood3181(n T x W start head k:A.α)
    (hstart:leP A (oneA A) start)(hh:leP A head (A.succ n))
    (hi:leP A (A.add start k) T)(hn:leP A n T)
    (fr:RowFrame3021 A P q b n T x W (A.add start k) head (num M 6) (A.succ k) k):
    shapeI2997 M q b n T (A.add start k) W∧LiveRow3181 A P n T (A.add start k) W:=by
  have hp:leP A (A.succ k) (A.add start k):=by
    have h:=sumMono3181 A P _ _ _ _ hstart (le_refl A C k)
    rw [show oneA A=A.succ A.zero from rfl,succ_add A C,zero_add A C] at h
    exact h
  have hs:ltP A (num M 6) q:=by rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 6 65 (by decide))
  exact frameGood3181 A P _ _ _ _ _ _ _ _ _ hs hh hp hi hn fr

include P in
theorem rewindGood3181(n T x W start head k p:A.α)
    (hstart:leP A p start)(hh:leP A head (A.succ n))
    (hi:leP A (A.add start k) T)(hn:leP A n T)
    (fr:RowFrame3021 A P q b n T x W (A.add start k) head (num M 2) p A.zero):
    shapeI2997 M q b n T (A.add start k) W∧LiveRow3181 A P n T (A.add start k) W:=by
  have hs:ltP A (num M 2) q:=by rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 2 65 (by decide))
  exact frameGood3181 A P _ _ _ _ _ _ _ _ _ hs hh (le_trans A C _ _ _ hstart (add_ge_left A _ _)) hi hn fr

include P in
theorem resetGood3181(n T x W start k p:A.α)
    (hh:leP A p (A.succ n))
    (hi:leP A (A.add start k) T)(hn:leP A n T)
    (fr:RowFrame3021 A P q b n T x W (A.add start k) p (num M 3) A.zero A.zero):
    shapeI2997 M q b n T (A.add start k) W∧LiveRow3181 A P n T (A.add start k) W:=by
  have hs:ltP A (num M 3) q:=by rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P 3 65 (by decide))
  exact frameGood3181 A P _ _ _ _ _ _ _ _ _ hs hh (zero_le A C _) hi hn fr
#print axioms frameGood3181
#print axioms carryGood3181
#print axioms rewindGood3181
#print axioms resetGood3181
end ATG.PAResearch.L2781
