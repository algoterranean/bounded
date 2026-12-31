import TokenStats3417
import StrokeSyntax3423
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3423
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Literal actual raw stroke statistics, free [k,run,max,F].
def actualStatsD:DFormula:=dand (endingD3423 (.var 3) (.var 0) (.var 1)) (maximalD3423 (.var 3) (.var 0) (.var 2))

include P in
theorem actualStatsExact(F k run mx:A.α):
    feval E (statEnv A k run mx F) actualStatsD↔
      EndingRun A (RawStroke3423 A P F) k run∧MaxRun A (RawStroke3423 A P F) k mx:=by
  unfold actualStatsD
  rw [Arithmetic.dand_eval,endingExact3423 A P,maximalExact3423 A P]
  rfl

include P in
theorem actualStatsBase(F:A.α):feval E (statEnv A A.zero A.zero A.zero F) actualStatsD:=
  (actualStatsExact A P F _ _ _).mpr (maxRunBase3423 A P (RawStroke3423 A P F))

include P in
theorem actualStatsStep(F n m:A.α)(hn:n=A.mul m (num M 3)):StatStep A P actualStatsD F n m:=by
  intro k run mx hk hr hm hstats a0 a1 a2 ha0 ha0' ha1 ha1' ha2 ha2' h0 h1 h2
  obtain ⟨hR,hM⟩:=(actualStatsExact A P F k run mx).mp hstats
  have hi:ltP A (A.succ (A.succ (tokenPos A P k))) (A.succ n):=(tokenInputPay A P k m n hk hn).2.2
  have hb:ltP A (A.succ (A.succ (A.mul k (num M 3)))) n:=(succ_le_lt A C _ _).mp ((lt_succ_le A C _ _).mp hi)
  have hsym:RawStroke3423 A P F k↔tokenValue a0 a1 a2=4:=strokeSymbols3423 A P n k F a0 a1 a2 ha0 ha0' ha1 ha1' ha2 ha2' hb
    (by simpa [tokenPos,scEq3005 A P] using h0)
    (by simpa [tokenPos,scEq3005 A P] using h1)
    (by simpa [tokenPos,scEq3005 A P] using h2)
  by_cases h:tokenValue a0 a1 a2=4
  · rw [if_pos h]
    exact (actualStatsExact A P F _ _ _).mpr ⟨endingRunStroke3423 A P _ _ _ hR (hsym.mpr h),
      maxRunStroke3423 A P _ _ _ _ hR hM (hsym.mpr h)⟩
  · rw [if_neg h]
    have hnot:¬RawStroke3423 A P F k:=fun hs=>h (hsym.mp hs)
    exact (actualStatsExact A P F _ _ _).mpr ⟨endingRunOther3423 A P _ _ hnot,maxRunOther3423 A P _ _ _ hM hnot⟩

-- Actual cumulative suffix and maximum of raw stroke tokens at each
-- internal boundary; not merely existential unary metadata.
include P in
theorem semanticTokenAll(ρ:A.Env)(m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hn:n=A.mul m (num M 3))
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    ∀k,leP A k m→∃t run mx,leP A t (paidRow A k (tokenBudget A m))∧leP A run mx∧leP A mx k∧
      WidthFrame A P q b n T t (num M 1) (tokenPos A P k) (A.succ run) mx W∧
      EndingRun A (RawStroke3423 A P F) k run∧MaxRun A (RawStroke3423 A P F) k mx:=by
  intro k hk
  obtain ⟨t,run,mx,ht,hr,hm,hf,hstats⟩:=statsAll A P actualStatsD ρ m q b n T e W F ctx hWrap hn hT
    (actualStatsBase A P F) (actualStatsStep A P F n m hn) k hk
  exact ⟨t,run,mx,ht,hr,hm,hf,(actualStatsExact A P F k run mx).mp hstats⟩

#print axioms actualStatsExact
#print axioms actualStatsBase
#print axioms actualStatsStep
#print axioms semanticTokenAll
end ATG.PAResearch.A3417
