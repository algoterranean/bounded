import ParserShape3181
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093 ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3
local notation "q" => num M 66
local notation "b" => num M 7
local notation "τ" => parserTime3093 A P
-- Arbitrary parser cut, particularly first failed close before carry.
-- Transfer shape/live from full owner schedule to actual spliced word.
include P in
theorem parserTransfer3181(F N x u v T origin count U V:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframes:PackedFullFrames3125 A P F N x u v T origin U)
    (hOrigin:leP A (A.mul three N) origin)
    (hcount:leP A count (A.succ (τ u v N)))
    (ht:leP A (A.add origin count) T)
    (hagree:∀i,leP A i T→ltP A i (A.add origin count)→RowAgree3149 A P (A.mul three N) T i U V):
    ∀row,ltP A row count→shapeI2997 M q b (A.mul three N) T (A.add origin row) V∧
      LiveRow3181 A P (A.mul three N) T (A.add origin row) V:=by
  intro row hr
  have hlt:=add_lt_mono_left A C _ _ origin hr
  have hroom:=lt_le A _ _ (lt_le_trans A C _ _ _ hlt ht)
  obtain ⟨hs,hl⟩:=parserShapeLive3181 A P F N x u v T origin U row hg hc hframes hOrigin hroom
    (lt_le_trans A C _ _ _ hr hcount)
  have h:=hagree _ hroom hlt
  exact ⟨(shapeAgree3173 A P _ T _ U V h).mp hs,(liveAgree3181 A P _ T _ U V h).mp hl⟩
#print axioms parserTransfer3181
end ATG.PAResearch.L2781
