import FrameExtract3021
import AnyRow3013
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

-- Exact two physical tape rows with identical represented backing word
-- and cursor. An actual valid trit read is preserved by writing itself.
include P in
theorem stableTapeWrite3029(n T x row cursor p W v:A.α)
    (hp:leP A p T)
    (h0:linkedTape2957 A P q b n T row x cursor W)
    (h1:linkedTape2957 A P q b n T (sc M row) x cursor W)
    (hv:pairAtI M W (cellAtI M q b n T row A.zero p) v):
    workUpdateI M q b n T row A.zero p v W:=by
  intro j hj
  obtain ⟨hl,hh⟩:=h0 j hj
  obtain ⟨hl',hh'⟩:=h1 j hj
  have el:=hl.trans hl'.symm
  have eh:=hh.trans hh'.symm
  constructor
  · intro he
    subst j
    rcases hv with ⟨h,ha,hb⟩|⟨h,ha,hb⟩|⟨h,ha,hb⟩
    · exact Or.inl ⟨h,fun hp=>ha (el.mpr hp),fun hp=>hb (eh.mpr hp)⟩
    · exact Or.inr (Or.inl ⟨h,fun hp=>ha (el.mpr hp),eh.mp hb⟩)
    · exact Or.inr (Or.inr ⟨h,el.mp ha,fun hp=>hb (eh.mpr hp)⟩)
  · intro _
    exact ⟨el,eh⟩

-- At origin the actual first work tape is blank; within the assignment
-- it has a nonblank physical trit. Cursor zero means current backing word.
include P in
theorem rewindOrigin3029(n T x row W:A.α)
    (ht:linkedTape2957 A P q b n T row x A.zero W):
    pairAtI M W (cellAtI M q b n T row A.zero A.zero) A.zero:=by
  obtain ⟨hl,hh⟩:=ht A.zero (zero_le A C _)
  exact Or.inl ⟨rfl,fun hb=>originBlank2957 A P x n A.zero A.zero (Or.inl rfl) (hl.mp hb),
    fun hb=>originBlank2957 A P x n A.zero (oneA A) (Or.inr rfl) (hh.mp hb)⟩

include P in
theorem rewindDigit3029(n T x row j W:A.α)(hj:ltP A j n)(hp:leP A (A.succ j) T)
    (ht:linkedTape2957 A P q b n T row x A.zero W):
    ∃w:Nat,0<w∧w<3∧pairAtI M W (cellAtI M q b n T row A.zero (A.succ j)) (num M w):=by
  obtain ⟨hl,hh⟩:=ht _ hp
  by_cases hb:(M).bit j x
  · exact ⟨2,by decide,by decide,Or.inr (Or.inr ⟨rfl,
      hl.mpr ((tapeAtTrue2949 A P _ _ _ _ hj).mpr ⟨zero_le A C _,hb⟩),
      fun hp=>((tapeAtFalse2949 A P _ _ _ _ hj).mp (hh.mp hp)) ⟨zero_le A C _,hb⟩⟩)⟩
  · exact ⟨1,by decide,by decide,Or.inr (Or.inl ⟨zero_add A C _,
      fun hp=>hb ((tapeAtTrue2949 A P _ _ _ _ hj).mp (hl.mp hp)).2,
      hh.mpr ((tapeAtFalse2949 A P _ _ _ _ hj).mpr (fun hp=>hb hp.2))⟩)⟩

#print axioms stableTapeWrite3029
#print axioms rewindOrigin3029
#print axioms rewindDigit3029
end ATG.PAResearch.L2781
