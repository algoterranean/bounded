import RankCells3353
namespace ATG.PAResearch.A3353
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C
local notation "B" => expanded_beta A C
local notation "L" => expanded_length_laws A C

include P in
theorem zeroBitAll (k:A.α):¬(M).bit k A.zero:=by
  intro hb
  change BitRel E Q A.zero k at hb
  obtain ⟨y,⟨a,b,hLocal,hy⟩,hRem⟩:=hb
  have hz:=div_zero_all E H I Q L k a b hLocal k (le_refl A C k)
  rw [hy,hz] at hRem
  change (expanded A C).rem A.zero (twoA A)=oneA A at hRem
  rw [rem_zero_two A P] at hRem
  exact (C).noZero A.zero hRem.symm

include P in
theorem numericRankZero (b j:A.α):¬numericRankBit A P b A.zero j:=by
  rintro ⟨k,_,hk⟩
  exact zeroBitAll A P k hk

include P in
theorem numericRankTop (q:A.α):
    ∃b:A.α,b=(M).length (A.succ q)∧leP A (oneA A) b∧numericRankBit A P b (A.succ q) A.zero:=by
  obtain ⟨i,hi⟩:=highest_internal_exists E H B I Q L (A.succ q) ((C).noZero q)
  have he:A.succ i=(M).length (A.succ q):=
    (actualWordGraphs E H B I Q L).len_exact _ _ |>.mp (Or.inr ⟨i,rfl,hi⟩)
  refine ⟨A.succ i,he,?_,i,?_,actual_last_bit A P _ _ he.symm⟩
  · exact (succ_le_lt A C _ _).mpr (succ_pos A C i)
  · rw [zero_add A C]

#print axioms zeroBitAll
#print axioms numericRankZero
#print axioms numericRankTop
end ATG.PAResearch.A3353
