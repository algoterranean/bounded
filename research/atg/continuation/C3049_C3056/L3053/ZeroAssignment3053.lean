import InitLocal3053
import RewindGrid3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "q" => num M 66
local notation "b" => num M 7

include P in
theorem zeroAssignment3053(n:A.α):
    ∃x,(M).length x=A.succ n∧∀j,ltP A j n→¬(M).bit j x:=by
  obtain ⟨x,hlen,hbits,_⟩:=actual_marked_comprehension A P (.neg (.eq .zero .zero)) n (fun _=>A.zero)
  refine ⟨x,hlen,?_⟩
  intro j hj hb
  exact ((hbits j hj).mp hb) rfl

-- Fully allocated false initialization tape equals the genuine marked
-- all-zero assignment representation used by the existing rewind grid.
include P in
theorem fullScanFromLinked3053(n T row x W:A.α)
    (hz:∀j,ltP A j n→¬(M).bit j x)
    (ht:linkedTape2957 A P q b n T row x A.zero W):
    InitialTape3045 A P n T row n W:=by
  intro p hp
  obtain ⟨hl,hh⟩:=ht p hp
  rcases zero_or_succ A C p with rfl|⟨j,rfl⟩
  · exact ⟨fun h=>originBlank2957 A P x n A.zero A.zero (Or.inl rfl) (hl.mp h),
      ⟨fun h=>False.elim (originBlank2957 A P x n A.zero (oneA A) (Or.inr rfl) (hh.mp h)),
        fun h=>False.elim (lt_irrefl A C _ h.1)⟩⟩
  · by_cases hj:ltP A j n
    · have hf:¬(leP A A.zero j∧(M).bit j x):=fun h=>hz j hj h.2
      exact ⟨fun h=>hf ((tapeAtTrue2949 A P _ _ _ _ hj).mp (hl.mp h)),
        ⟨fun _=>⟨succ_pos A C _,(succ_le_lt A C _ _).mpr hj⟩,
          fun _=>hh.mpr ((tapeAtFalse2949 A P _ _ _ _ hj).mpr hf)⟩⟩
    · have hn:=not_lt_le A C _ _ hj
      exact ⟨fun hb=>tapeAfterBlank2949 A P x n A.zero j A.zero hn (Or.inl rfl) (hl.mp hb),
        ⟨fun hb=>False.elim (tapeAfterBlank2949 A P x n A.zero j (oneA A) hn (Or.inr rfl) (hh.mp hb)),
          fun hb=>False.elim (hj ((succ_le_lt A C _ _).mp hb.2))⟩⟩

#print axioms zeroAssignment3053
#print axioms fullScanFromLinked3053
end ATG.PAResearch.L2781
