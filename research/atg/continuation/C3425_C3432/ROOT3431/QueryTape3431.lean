import QueryRead3431
namespace ATG.PAResearch.ROOT3431
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3377 ATG.PAResearch.A3409 ATG.PAResearch.A3425
open scoped Classical
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- The same actual physical packed row contains the two delimiters and
-- every copied bit, in its literal work1 positions, even for internal k.
-- This does not assert that the next core simulation has executed.
include P in
theorem actualQueryTape3431(q b n T row s ip h mx k F W:A.α)
    (hf:QFrame A P q b n T row s ip h mx k (oneA A) F W)
    (hpay:leP A (A.add (queryBase3431 A mx) k) T):
    pairAtI M W (sCellAt M q b n T row (num M 1) (A.succ mx)) (num M 2)∧
    pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) k)) (num M 2)∧
    (∀i,ltP A i k→pairAtI M W
       (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))
       (if (M).bit i F then num M 1 else A.zero))∧
    (∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero)∧
    (M).bit (sOutLen M q b n T row A.zero) W:=by
  obtain ⟨hHead,hHot,hCells⟩:=hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
  have hLeft:leP A (A.succ mx) T:=le_trans A C _ _ _ (lt_le A _ _ (queryBeyond A P mx k)) hpay
  have hL:=hCells (A.succ mx) hLeft
  rw [queryLeftMarker3431 A P] at hL
  have hR:=hCells _ hpay
  rw [queryRightMarker3431 A P] at hR
  refine ⟨hL,hR,?_,?_,hf.2⟩
  · intro i hi
    have hBound:leP A (A.add (queryBase3431 A mx) i) T:=
      le_trans A C _ _ _ (add_mono_left A C _ _ _ (lt_le A _ _ hi)) hpay
    have hb:=hCells _ hBound
    rw [queryPayload3431 A P mx k F i (oneA A) hi] at hb
    exact hb
  · intro p hp
    have hz:=(hf.1.2.2 A.zero (numeralLt A P 0 2 (by decide))).2.2 p hp
    simpa [QV] using hz
#print axioms actualQueryTape3431
end ATG.PAResearch.ROOT3431
