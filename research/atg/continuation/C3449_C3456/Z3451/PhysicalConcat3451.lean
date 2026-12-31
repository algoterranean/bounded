import FirstClauseCode3451
namespace ATG.PAResearch.Z3451
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3379
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- This physical interface requires no scratch state or head positions.
-- It reads exactly the two actual raw bit ranges. In particular it
-- survives eventual scratch wiping and query rewind.
include P in
theorem physicalConcatRead3451(q b n T row mx k F a B W:A.α)
    (hF:∀i,ltP A i k→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))
      (if (M).bit i F then num M 1 else A.zero))
    (hB:∀i,ltP A i a→pairAtI M W (sCellAt M q b n T row (num M 1) (A.add (appendBase3447 A mx k) i))
      (if (M).bit i B then num M 1 else A.zero)):
    ∃V,QuerySlice3443 A P q b n T row mx (A.add k a) W V∧MarkedConcat3443 A P k a F B V∧
      ∀U,QuerySlice3443 A P q b n T row mx (A.add k a) W U→U=V:=by
  obtain ⟨V,hv⟩:=actualQuerySlice3443 A P q b n T row mx (A.add k a) W
  have ho:∀i,ltP A i k→((M).bit i V↔(M).bit i F):=by
    intro i hi
    have hlt:=lt_le_trans A C _ _ _ hi (add_ge_left A k a)
    apply (hv.2.2 i hlt).trans
    have hp:=hF i hi
    by_cases hb:(M).bit i F
    · rw [if_pos hb] at hp
      exact ⟨fun _=>hb,fun _=>(tritLow3443 A P W _ true hp).mpr rfl⟩
    · rw [if_neg hb] at hp
      exact ⟨fun h=>False.elim (Bool.noConfusion ((tritLow3443 A P W _ false hp).mp h)),fun h=>False.elim (hb h)⟩
  have ha:∀i,ltP A i a→((M).bit (A.add k i) V↔(M).bit i B):=by
    intro i hi
    have hh:=hv.2.2 (A.add k i) (add_lt_mono_left A C _ _ _ hi)
    rw [←ATG.PAResearch.L2525.add_assoc A C] at hh
    apply hh.trans
    have hp:=hB i hi
    by_cases hb:(M).bit i B
    · rw [if_pos hb] at hp
      exact ⟨fun _=>hb,fun _=>(tritLow3443 A P W _ true hp).mpr rfl⟩
    · rw [if_neg hb] at hp
      exact ⟨fun h=>False.elim (Bool.noConfusion ((tritLow3443 A P W _ false hp).mp h)),fun h=>False.elim (hb h)⟩
  exact ⟨V,hv,⟨hv.1,hv.2.1,ho,ha⟩,fun U hu=>querySliceUnique3443 A P _ _ _ _ _ _ _ _ _ _ hu hv⟩

#print axioms physicalConcatRead3451
end ATG.PAResearch.Z3451
