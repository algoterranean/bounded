import GrammarUpper3427
namespace ATG.PAResearch.Z3427
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.ROOT3423
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- A positive realized longest stroke block itself supplies an actual
-- maximum literal name. No pre-existing maximum-name existence premise.
include P in
theorem positiveMaxName3427(F N mx:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hm:MaxRun A (RawStroke3423 A P F) N mx)(hp:ltP A A.zero mx):
    ∃cap,MaxName3331 (GlobalRawCode M F N) cap∧mx=A.succ cap:=by
  obtain ⟨s,he,hb⟩:=hm.1
  obtain ⟨cap,hcap,hupper⟩:=strokeBlockOwner3427 A P F N s mx hg hp he hb
  obtain ⟨s',he',hb'⟩:=nameStrokeBlock3423 A P F N cap hcap
  have hlower:leP A (A.succ cap) mx:=hm.2 s' (A.succ cap) he' hb'
  have heq:mx=A.succ cap:=le_antisymm A C _ _ hupper hlower
  refine ⟨cap,⟨?_,hcap⟩,heq⟩
  intro name hn
  obtain ⟨s'',he'',hb''⟩:=nameStrokeBlock3423 A P F N name hn
  have hh:=hm.2 s'' (A.succ name) he'' hb''
  rw [heq] at hh
  exact (lt_succ_le A C _ _).mp ((succ_le_lt A C _ _).mp hh)

include P in
theorem positiveMaxIffName3427(F N mx:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)(hm:MaxRun A (RawStroke3423 A P F) N mx):
    ltP A A.zero mx↔∃name,Name3331 (GlobalRawCode M F N) name:=by
  constructor
  · intro hp
    obtain ⟨cap,hcap,_⟩:=positiveMaxName3427 A P F N mx hg hm hp
    exact ⟨cap,hcap.2⟩
  · rintro ⟨name,hn⟩
    obtain ⟨s,he,hb⟩:=nameStrokeBlock3423 A P F N name hn
    exact lt_le_trans A C _ _ _ (succ_pos A C _) (hm.2 s (A.succ name) he hb)

include P in
theorem zeroMaxIffNoName3427(F N mx:A.α)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)(hm:MaxRun A (RawStroke3423 A P F) N mx):
    mx=A.zero↔¬(∃name,Name3331 (GlobalRawCode M F N) name):=by
  constructor
  · intro hzero hn
    have hp:ltP A A.zero mx:=(positiveMaxIffName3427 A P F N mx hg hm).mpr hn
    exact lt_irrefl A C _ (hzero ▸ hp)
  · intro hn
    rcases zero_or_succ A C mx with h|⟨k,h⟩
    · exact h
    · exact False.elim (hn ((positiveMaxIffName3427 A P F N mx hg hm).mp (h.symm ▸ succ_pos A C _)))

#print axioms positiveMaxName3427
#print axioms positiveMaxIffName3427
#print axioms zeroMaxIffNoName3427
end ATG.PAResearch.Z3427
