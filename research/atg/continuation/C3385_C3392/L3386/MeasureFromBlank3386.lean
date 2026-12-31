import MeasurePhase3386
namespace ATG.PAResearch.L3386
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 3

-- Blank input to entire measured width in SAME actual PrefixGood.
-- Horizon hypotheses explicit; no completed phase presumed.
include P in
theorem measuredFromBlank3386(raw:List Bool)(q b:Nat)(hq:6<q)(n T W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hTime:ltP A (A.add (num M 4) n) T)
    (hSize:leP A (A.succ n) T)
    (hInit:InitCert3370 raw q b)(hEntry:StdEntry3378 raw q b)(hMeasure:StdMeasure3378 raw q b):
    let row:=A.succ (A.add (num M 4) n)
    let q':=num M q
    let b':=num M b
    (M).bit (stateAtI M q' b' n T row (num M 6)) W∧
    (M).bit (inputAtI M q' b' n T row (A.succ n)) W∧
    (M).bit (headAtI M q' b' n T row J n) W∧
    (∀p,ltP A p n→ oneBits3346 A P W (cellAtI M q' b' n T row J (A.succ p)))∧
    twoBits3346 A P W (cellAtI M q' b' n T row J A.zero)∧
    twoBits3346 A P W (cellAtI M q' b' n T row J (A.succ n)):=by
  have h4:leP A (num M 4) (A.add (num M 4) n):=⟨n,rfl⟩
  have h3:ltP A (num M 3) T:=
    lt_le_trans A C _ _ _ (numLt3362 A P 3 4 (by decide))
      (le_trans A C _ _ _ h4 (lt_le A _ _ hTime))
  obtain ⟨hs,hi,hh,hw⟩:=entryMeasure3378 A P raw q b (by omega) n T W F hTrace h3 (lt_le A _ _ h3) hInit hEntry
  have hBase:MeasureCore3386 A P A.zero n (num M q) (num M b) T (num M 4) W:=by
    unfold MeasureCore3386
    rw [(C).add0]
    refine ⟨hs,?_,?_,?_,?_⟩
    · exact hi
    · exact hh
    · intro p hp
      exact False.elim ((not_lt_zero A C p) hp)
    · rcases hw with ⟨he,_,_⟩|⟨he,_,_⟩|⟨_,h0,h1⟩
      · exact False.elim ((digitSeparation3269 A P).2.1 he.symm)
      · exact False.elim ((digitSeparation3269 A P).2.2 he.symm)
      · exact ⟨h0,h1⟩
  exact measureExit3386 A P raw q b hq n T (num M 4) W F hTrace hMeasure hTime hSize hBase
#print axioms measuredFromBlank3386
end ATG.PAResearch.L3386
