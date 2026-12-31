import GrammarHorizon3443
import FirstRound3441
import ToQueryInduct3441
import ToEndInduct3441
namespace ATG.PAResearch.Z3443
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.D3356 ATG.PAResearch.D3428 ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
open ATG.PAResearch.A3441
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def firstCountTime3443(start mx:A.α):A.α:=A.succ (metaTime A start mx)
def firstQueryTime3443(start mx d:A.α):A.α:=A.succ (A.add (firstCountTime3443 A start mx) d)
def firstEndTime3443(start mx d n:A.α):A.α:=A.succ (A.add (firstQueryTime3443 A start mx d) n)

include P in
theorem firstQueryGap3443(mx:A.α)(hm:leP A (num M 1) mx):
    ∃d,leP A d mx∧A.add (num M 2) d=A.succ mx:=by
  have hn:mx≠A.zero:=by
    intro he
    have hh: num M 1=A.zero:=le_antisymm A C _ _ (he ▸ hm) (zero_le A C _)
    exact nOneNe A P hh
  obtain ⟨d,hd⟩:=(zero_or_succ A C mx).resolve_left hn
  refine ⟨d,hd ▸ lt_le A _ _ (lt_self_succ A C _),?_⟩
  rw [hd,show num M 2=A.succ (A.succ A.zero) from by rw [ATG.PAResearch.A3433.numTwoSucc A P,ATG.PAResearch.A3433.numOneSucc A P]]
  rw [succ_add A C,succ_add A C,zero_add A C]

-- On the very same W, the literal first positive round reaches state28
-- with the original query intact, metadata consumed at slot1 and scratch
-- counter1. Actual stroke append occurs after this endpoint.
include P in
theorem grammarFirstEnd3443(ρ:A.Env)(q b n T start e W F mx d:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)
    (hf:GrammarQueryReady3435 A P q b n T start mx F W)
    (hm:leP A (num M 1) mx)(hd:A.add (num M 2) d=A.succ mx)
    (hEnd:leP A (firstEndTime3443 A start mx d n) T):
    CountFrame A P q b n T (firstEndTime3443 A start mx d n) (num M 28) (A.succ n)
      (num M 2) (A.add (queryBase3431 A mx) n) mx n F (num M 1) (num M 1) A.zero W:=by
  have h3:ltP A (A.add (firstQueryTime3443 A start mx d) n) T:=(succ_le_lt A C _ _).mp hEnd
  have hQ:leP A (firstQueryTime3443 A start mx d) T:=
    le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h3)
  have h2:ltP A (A.add (firstCountTime3443 A start mx) d) T:=(succ_le_lt A C _ _).mp hQ
  have hC:leP A (firstCountTime3443 A start mx) T:=
    le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ h2)
  have h1:ltP A (metaTime A start mx) T:=(succ_le_lt A C _ _).mp hC
  have ha:=firstRoundPositive A P ρ q b n T start e W F mx ctx h1 hm hf.frame
  have hc:=firstCountAsFrame A P q b n T (firstCountTime3443 A start mx) W mx F ha
  have hq:=toQueryExit A P ρ q b n T (firstCountTime3443 A start mx) e W F mx d ctx h2 hd hm hc
  exact toEndExit A P ρ q b n T (firstQueryTime3443 A start mx d) e W F mx ctx h3 hm hq

-- Physical input dimension n unchanged; the numeric raw query at the
-- actual state28 row equals F, not merely a satisfiability equivalent copy.
include P in
theorem grammarFirstEndRead3443(ρ:A.Env)(q b n T start e W F mx d:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)
    (hf:GrammarQueryReady3435 A P q b n T start mx F W)
    (hm:leP A (num M 1) mx)(hd:A.add (num M 2) d=A.succ mx)
    (hEnd:leP A (firstEndTime3443 A start mx d n) T)(hlen:(M).length F=A.succ n):
    let row:=firstEndTime3443 A start mx d n
    CountFrame A P q b n T row (num M 28) (A.succ n)
      (num M 2) (A.add (queryBase3431 A mx) n) mx n F (num M 1) (num M 1) A.zero W∧
    QuerySlice3443 A P q b n T row mx n W F∧
    (∀V,QuerySlice3443 A P q b n T row mx n W V→V=F):=by
  have h:=grammarFirstEnd3443 A P ρ q b n T start e W F mx d ctx hf hm hd hEnd
  obtain ⟨V,hv,he,huniq⟩:=countedQuerySlice3443 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hm hf.tape.paid hlen
  subst V
  exact ⟨h,hv,huniq⟩

#print axioms firstQueryGap3443
#print axioms grammarFirstEnd3443
#print axioms grammarFirstEndRead3443
end ATG.PAResearch.Z3443
