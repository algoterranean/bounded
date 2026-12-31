import StaticKeep3253
namespace ATG.PAResearch.A3353
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2549 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Free variables [MSB offset j, ordinal z, width b,...].
-- Existential k is the low binary bit index with j+k+1=b.
def rankCellD : DFormula :=
  .ex (dand (.eq (.succ (.add (.var 1) (.var 0))) (.var 3))
    (bitD (.var 2) (.var 0)))

include P in
theorem rankCellExact (b z j:A.α)(ρ:A.Env):
    feval E (Arithmetic.push j (Arithmetic.push z (Arithmetic.push b ρ))) rankCellD ↔
    ∃k,A.succ (A.add j k)=b∧(M).bit k z:=by
  unfold rankCellD
  change (∃k,feval E (Arithmetic.push k (Arithmetic.push j (Arithmetic.push z (Arithmetic.push b ρ)))) (dand _ _))↔_
  apply exists_congr
  intro k
  rw [Arithmetic.dand_eval, bitD_internal E H Q]
  rfl

-- No arithmetic overflow, support search, or rank representation is
-- assumed here: actual rank rows are the exact numeric ordinal bits.
include P in
theorem rankedWord (q b:A.α)(ρ:A.Env):
    ∃R:A.α,(M).length R=A.succ (A.mul (A.succ (A.succ q)) b)∧
      ∀z j,ltP A z (A.succ (A.succ q))→ltP A j b→
        ((M).bit (A.add (A.mul z b) j) R↔∃k,A.succ (A.add j k)=b∧(M).bit k z):=by
  obtain ⟨R,hLen,_,hRow⟩:=markedRowGrid2965 A P rankCellD (.eq .zero .zero) A.zero (A.succ (A.succ q)) b (Arithmetic.push b ρ)
  simp only [zero_add A C] at hLen
  refine ⟨R,hLen,?_⟩
  intro z j hz hj
  have h:((M).bit (rowAddr2965 A A.zero b z j) R↔_) := (hRow z j hz hj).trans (rankCellExact A P b z j ρ)
  unfold rowAddr2965 at h
  rwa [zero_add A C] at h

-- Exact numeric binary properties used by rankFormula.  The existence
-- of the rank word is already proved; the carry lemma for arbitrary
-- internal numerical successor remains a separate arithmetic step.
def numericRankBit (b z j:A.α):Prop :=
  ∃k,A.succ (A.add j k)=b∧(M).bit k z

include P in
theorem rankWordValid (q b:A.α)(ρ:A.Env)
    (hb:leP A (oneA A) b)
    (h0:∀j,ltP A j b→¬numericRankBit A P b A.zero j)
    (hl:numericRankBit A P b (A.succ q) A.zero)
    (hi:∀i,ltP A i (A.succ q)→∃p,ltP A p b∧
      ¬numericRankBit A P b i p∧numericRankBit A P b (A.succ i) p∧
      (∀j,ltP A j b→ltP A j p→(numericRankBit A P b i j↔numericRankBit A P b (A.succ i) j))∧
      ∀j,ltP A j b→ltP A p j→numericRankBit A P b i j∧¬numericRankBit A P b (A.succ i) j):
    ∃R:A.α,RankLocal3229 A P q b R∧
      ∀z j,ltP A z (A.succ (A.succ q))→ltP A j b→
        ((M).bit (A.add (A.mul z b) j) R↔numericRankBit A P b z j):=by
  obtain ⟨R,hLen,hRows⟩:=rankedWord A P q b ρ
  have hz:ltP A A.zero (A.succ (A.succ q)):=succ_pos A C _
  have hs:ltP A (A.succ q) (A.succ (A.succ q)):=lt_self_succ A C _
  have hb':ltP A A.zero b:=lt_le_trans A C _ _ _ (succ_pos A C A.zero) hb
  refine ⟨R,?_,hRows⟩
  refine ⟨by rw [hLen]; exact lt_le A _ _ (lt_self_succ A C _),hb,?_,?_,?_⟩
  · intro j hj hh
    apply h0 j hj
    apply (hRows A.zero j hz hj).mp
    rwa [zero_mul A C,zero_add A C]
  · have h:=(hRows (A.succ q) A.zero hs hb').mpr hl
    rwa [(C).add0] at h
  · intro i hi'
    obtain ⟨p,hp,h0',h1',hpre,hpost⟩:=hi i hi'
    have hi1:=lt_trans A C _ _ _ hi' hs
    have hi2:ltP A (A.succ i) (A.succ (A.succ q)):=
      (lt_succ_le A C _ _).mpr ((succ_le_lt A C _ _).mpr hi')
    refine ⟨p,hp,fun h=>h0' ((hRows i p hi1 hp).mp h),(hRows (A.succ i) p hi2 hp).mpr h1',?_,?_⟩
    · intro j hj hjp
      exact (hRows i j hi1 hj).trans ((hpre j hj hjp).trans (hRows (A.succ i) j hi2 hj).symm)
    · intro j hj hpj
      exact ⟨(hRows i j hi1 hj).mpr (hpost j hj hpj).1,fun h=>(hpost j hj hpj).2 ((hRows (A.succ i) j hi2 hj).mp h)⟩

#print axioms rankCellExact
#print axioms rankedWord
#print axioms rankWordValid
end ATG.PAResearch.A3353
