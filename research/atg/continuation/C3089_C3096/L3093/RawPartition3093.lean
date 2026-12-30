import GrammarBits3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def literalEnd3093(i a:A.α):A.α:=A.add i (A.succ (A.succ a))

include P in
theorem rawLiteralEnd3093(Q:A.α→A.α→Prop)(i a p:A.α)(h:RawLiteralI M Q i a p):
    Q (literalEnd3093 A i a) (nv M 5):=by
  have he:=h.2.1
  change Q (A.add i (A.add a (nv M 2))) _ at he
  have htwo:A.add a (nv M 2)=A.succ (A.succ a):=by
    rw [numNV3085 A P,show num M 2=A.succ (A.succ A.zero) from numTwo2965 A P,(C).addS,(C).addS,(C).add0]
  rw [htwo] at he
  exact he

include P in
theorem literalInterior3093(Q:A.α→A.α→Prop)(i a p j:A.α)(h:RawLiteralI M Q i a p)
    (hlo:ltP A i j)(hhi:ltP A j (literalEnd3093 A i a)):Q j (nv M 4):=by
  obtain ⟨k,hk⟩:=hlo
  have hl:ltP A (A.succ k) (A.succ (A.succ a)):=(add_lt_cancel_left A C _ _ i) (hk.symm ▸ hhi)
  have hu:leP A (A.succ k) (A.succ a):=(lt_succ_le A C _ _).mp hl
  have h1:leP A (oneA A) (A.succ k):=⟨k,by rw [add_comm A C,add_one A C]⟩
  have hu':(M).le (A.succ k) (suc M a):=by rw [show suc M a=A.succ a from scEq3005 A P a];exact hu
  exact hk ▸ h.2.2 (A.succ k) h1 hu'

-- Every occupied literal position has one of the original four
-- non-delimiter tokens. The exact interval excludes clause delimiters.
include P in
theorem literalOccupied3093(Q:A.α→A.α→Prop)(i a p j:A.α)
    (h:RawLiteralI M Q i a p)(hlo:leP A i j)(hhi:leP A j (literalEnd3093 A i a)):
    Q j (nv M 2)∨Q j (nv M 3)∨Q j (nv M 4)∨Q j (nv M 5):=by
  rcases (le_lt_or_eq A C _ _).mp hlo with hlt|he
  · rcases (le_lt_or_eq A C _ _).mp hhi with hlt'|he'
    · exact Or.inr (Or.inr (Or.inl (literalInterior3093 A P Q i a p j h hlt hlt')))
    · rw [he'];exact Or.inr (Or.inr (Or.inr (rawLiteralEnd3093 A P Q i a p h)))
  · rw [←he]
    rcases h.1 with hh|hh
    · exact Or.inr (Or.inl hh.2)
    · exact Or.inl hh.2

-- Distinct literal starts in a token-unique raw window have disjoint
-- whole intervals. This is an actual parser fact, not an assumption of
-- a nonoverlapping descriptor table.
include P in
theorem literalDisjoint3093(Q:A.α→A.α→Prop)(i a p j a' p':A.α)
    (hu:∀k c d,Q k c→Q k d→c=d)
    (h:RawLiteralI M Q i a p)(h':RawLiteralI M Q j a' p')(hij:ltP A i j):
    ltP A (literalEnd3093 A i a) j:=by
  by_cases ht:ltP A (literalEnd3093 A i a) j
  · exact ht
  · have hle:leP A j (literalEnd3093 A i a):=not_lt_le A C _ _ ht
    rcases (le_lt_or_eq A C _ _).mp hle with hlt|he
    · have hs:=literalInterior3093 A P Q i a p j h hij hlt
      rcases h'.1 with hh|hh
      · have hz:=hu _ _ _ hs hh.2
        rw [numNV3085 A P,numNV3085 A P] at hz
        have :4=3:=numInj2981 A P hz
        omega
      · have hz:=hu _ _ _ hs hh.2
        rw [numNV3085 A P,numNV3085 A P] at hz
        have :4=2:=numInj2981 A P hz
        omega
    · have hs:=rawLiteralEnd3093 A P Q i a p h
      rw [←he] at hs
      rcases h'.1 with hh|hh
      · have hz:=hu _ _ _ hs hh.2
        rw [numNV3085 A P,numNV3085 A P] at hz
        have :5=3:=numInj2981 A P hz
        omega
      · have hz:=hu _ _ _ hs hh.2
        rw [numNV3085 A P,numNV3085 A P] at hz
        have :5=2:=numInj2981 A P hz
        omega

#print axioms rawLiteralEnd3093
#print axioms literalInterior3093
#print axioms literalOccupied3093
#print axioms literalDisjoint3093
end ATG.PAResearch.L2781
