import ClearCells3455
import AppendTail3447
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.A3377
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
local notation "C" => core_of_literal_PA A P
include P in
theorem clearFullTape3455(q b n T row s ip h mx k F r a B out W:A.α)
 (hr:leP A r mx)(hpay:leP A (A.add (appendBase3447 A mx k) a) T)
 (hf:ClearFrame A P q b n T row s ip h mx k F r a B out W):
 pairAtI M W (sCellAt M q b n T row (num M 1) (A.succ mx)) (num M 2)∧
 (∀i,ltP A i k→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))
  (if (M).bit i F then num M 1 else A.zero))∧
 (∀i,ltP A i a→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (appendBase3447 A mx k) i))
  (if (M).bit i B then num M 1 else A.zero))∧
 pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (appendBase3447 A mx k) a)) (num M 2)∧
 (∀p,leP A p T→ltP A (A.add (appendBase3447 A mx k) a) p→pairAtI M W (sCellAt M q b n T row (num M 1) p) A.zero)∧
 (∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero)∧
 (M).bit (sOutLen M q b n T row out) W:=by
 obtain ⟨_,_,hCells⟩:=hf.1.2.2 (num M 1) (numeralLt A P 1 2 (by decide))
 have hb:leP A (appendBase3447 A mx k) T:=le_trans A C _ _ _ (add_ge_left A _ _) hpay
 have hLeft:leP A (A.succ mx) T:=le_trans A C _ _ _ (lt_le A _ _ (queryBeyond A P mx k)) hb
 have hl:=hCells _ hLeft
 rw [clearQueryMarker3455 A P _ _ _ _ _ _ hr] at hl
 have hR:=hCells _ hpay
 rw [clearQuery3455 A P _ _ _ _ _ _ _ _ (nOneNe A P),appendRightMarker3447 A P] at hR
 refine ⟨hl,?_,?_,hR,?_,?_,hf.2⟩
 · intro i hi
   have hp:leP A (A.add (queryBase3431 A mx) i) T:=le_trans A C _ _ _ (add_mono_left A C _ _ _ (lt_le A _ _ hi)) hb
   have hx:=hCells _ hp
   rw [clearQueryData3455 A P _ _ _ _ _ _ _ hi hr] at hx
   exact hx
 · intro i hi
   have hp:leP A (A.add (appendBase3447 A mx k) i) T:=le_trans A C _ _ _ (add_mono_left A C _ _ _ (lt_le A _ _ hi)) hpay
   have hx:=hCells _ hp
   rw [clearAppendedData3455 A P _ _ _ _ _ _ _ hi] at hx
   exact hx
 · intro p hpt hp
   have hh:=hCells p hpt
   rw [clearQuery3455 A P _ _ _ _ _ _ _ _ (nOneNe A P),appendTail3447 A P _ _ _ _ _ _ _ _ _ hr hp] at hh
   exact hh
 · intro p hp
   have hh:=(hf.1.2.2 A.zero (numeralLt A P 0 2 (by decide))).2.2 p hp
   simpa [ClearV] using hh
#print axioms clearFullTape3455
end ATG.PAResearch.ROOT3455
