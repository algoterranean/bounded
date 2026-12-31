import GreedyInvariant3483
namespace ATG.PAResearch.Z3483
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.Z3379 ATG.PAResearch.Z3339 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451 ATG.PAResearch.Z3459 ATG.PAResearch.Z3467 ATG.PAResearch.Z3475
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval teval)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
def GreedyExists3483(q b n T W F cap K₀ base cost r:A.α):Prop:=
 ∃row N U,GreedyPacket3483 A P q b n T W F cap K₀ base cost r row N U

-- Free [r,q,b,n,T,W,F,cap,K0,base,cost].
def greedyLoopD3483:DFormula:=
 .imp (dle (.var 0) (.succ (.var 7))) (.ex (.ex (.ex greedyD3483)))
def greedyLoopEnv3483(q b n T W F cap K₀ base cost:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>W|5=>F|6=>cap|7=>K₀|8=>base|_=>cost

include P in
theorem greedyLoopExact3483(q b n T W F cap K₀ base cost r:A.α):
 feval E (Arithmetic.push r (greedyLoopEnv3483 A q b n T W F cap K₀ base cost)) greedyLoopD3483↔
 (leP A r (A.succ cap)→GreedyExists3483 A P q b n T W F cap K₀ base cost r):=by
 unfold greedyLoopD3483 GreedyExists3483
 change (feval E _ (dle _ _)→∃row N U,feval E
   (Arithmetic.push U (Arithmetic.push N (Arithmetic.push row (Arithmetic.push r (greedyLoopEnv3483 A q b n T W F cap K₀ base cost))))) greedyD3483)↔_
 rw [Arithmetic.dle_eval E H]
 apply imp_congr_right;intro hr
 apply exists_congr;intro row
 apply exists_congr;intro N
 apply exists_congr;intro U
 have he:Arithmetic.push U (Arithmetic.push N (Arithmetic.push row (Arithmetic.push r (greedyLoopEnv3483 A q b n T W F cap K₀ base cost))))=
    greedyEnv3483 A U N row r q b n T W F cap K₀ base cost:=by
   funext j
   rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|j<;>rfl
 rw [he]
 exact greedyDExact3483 A P U N row r q b n T W F cap K₀ base cost hr

-- Induction on literal formula, including actual polynomial time/query
-- potentials. Explicit step on the same W; no external arbitrary predicate.
include P in
theorem greedyLoop3483(q b n T W F cap K₀ base cost:A.α)
 (hb:GreedyExists3483 A P q b n T W F cap K₀ base cost A.zero)
 (hs:∀r,ltP A r (A.succ cap)→GreedyExists3483 A P q b n T W F cap K₀ base cost r→
   GreedyExists3483 A P q b n T W F cap K₀ base cost (A.succ r)):
 ∀r,leP A r (A.succ cap)→GreedyExists3483 A P q b n T W F cap K₀ base cost r:=by
 let η:=greedyLoopEnv3483 A q b n T W F cap K₀ base cost
 have hbase:feval E (Arithmetic.push A.zero η) greedyLoopD3483:=
   (greedyLoopExact3483 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hb)
 have hstep(r:A.α)(h:feval E (Arithmetic.push r η) greedyLoopD3483):
   feval E (Arithmetic.push (A.succ r) η) greedyLoopD3483:=by
   apply (greedyLoopExact3483 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hr
   have hlt:ltP A r (A.succ cap):=(succ_le_lt A C _ _).mp hr
   exact hs r hlt ((greedyLoopExact3483 A P _ _ _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt))
 intro r hr
 exact (greedyLoopExact3483 A P _ _ _ _ _ _ _ _ _ _ _).mp
    (expanded_induction A C greedyLoopD3483 η hbase hstep r) hr

include P in
theorem greedyBudgetBase3483(q b n T W F cap K₀ base cost row N:A.α)
 (hrow:leP A row T)(hc:leP A row base)(hK:leP A (A.mul (nv M 3) N) K₀)
 (hN:ltP A A.zero N)(hF:@RawHead3331 M F N)
 (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
 (hcap:MaxName3331 (GlobalRawCode M F N) cap)(hsat:NumericSat A P F)
 (hf:ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ (A.succ cap))
   (A.succ cap) (A.mul (nv M 3) N) F A.zero A.zero W):
 GreedyExists3483 A P q b n T W F cap K₀ base cost A.zero:=by
 refine ⟨row,N,F,hrow,zero_le A C _,?_,?_,hf,hN,hF,hg,hcap,hsat,prefixSemBase3467 A P _ _ _ _ _ _ _⟩
 · simpa only [(C).mul0,(C).add0] using hc
 · unfold queryCap3479
   simpa only [(C).mul0,(C).add0] using hK

#print axioms greedyLoopExact3483
#print axioms greedyLoop3483
#print axioms greedyBudgetBase3483
end ATG.PAResearch.Z3483
