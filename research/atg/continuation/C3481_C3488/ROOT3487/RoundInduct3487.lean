import RoundInvariant3487
import PrefixRound3467
namespace ATG.PAResearch.ROOT3487
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3467
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval teval)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def greedyEnv3487(q b n T mx cap F W:A.α):A.Env:=fun i=>match i with

 |0=>q
 |1=>b
 |2=>n
 |3=>T
 |4=>mx
 |5=>cap
 |6=>F
 |_=>W

include P in
theorem greedyEnvExact3487(q b n T mx cap F W r:A.α):
 feval E (Arithmetic.push r (greedyEnv3487 A q b n T mx cap F W)) roundExistsD3487↔
 (leP A r mx→RoundExists3487 A P q b n T mx cap F W r):=by
 exact roundExistsDExact3487 A P _

-- A literal PA induction rule for actual greedy frames, not Lean
-- induction on an arbitrary model element. Local step obligation is
-- explicit: only the actual core/branch coupling can discharge it.
include P in
theorem greedyAll3487(q b n T mx cap F W:A.α)
 (hbase:RoundExists3487 A P q b n T mx cap F W A.zero)
 (hstep:∀r,ltP A r mx→RoundExists3487 A P q b n T mx cap F W r→
    RoundExists3487 A P q b n T mx cap F W (A.succ r)):
 ∀r,leP A r mx→RoundExists3487 A P q b n T mx cap F W r:=by
 let ρ:=greedyEnv3487 A q b n T mx cap F W
 have hb:feval E (Arithmetic.push A.zero ρ) roundExistsD3487:=
   (greedyEnvExact3487 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>hbase)
 have hs (r:A.α)(h:feval E (Arithmetic.push r ρ) roundExistsD3487):
    feval E (Arithmetic.push (A.succ r) ρ) roundExistsD3487:=by
   apply (greedyEnvExact3487 A P _ _ _ _ _ _ _ _ _).mpr
   intro hr
   have hh:ltP A r mx:=(succ_le_lt A C _ _).mp hr
   exact hstep r hh ((greedyEnvExact3487 A P _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hh))
 intro r hr
 exact (greedyEnvExact3487 A P _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C roundExistsD3487 ρ hb hs r) hr

-- Initial actual state13 with original marked SAT input.
include P in
theorem greedyBase3487(q b n T mx cap F W row K N:A.α)
 (hrow:leP A row T)(hK:K=A.mul (nv M 3) N)(hN:ltP A A.zero N)
 (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
 (hcap:MaxName3331 (GlobalRawCode M F N) cap)(hsat:NumericSat A P F)
 (hf:ReboundFrame A P q b n T row (num M 13) (A.succ n) (A.succ mx) mx K F A.zero A.zero W):
 RoundExists3487 A P q b n T mx cap F W A.zero:=by
 exact ⟨row,K,N,F,hrow,zero_le A C _,hK,hN,hF,hg,hcap,hsat,prefixSemBase3467 A P _ _ _ _ _ _ _,hf⟩

-- Full internal mxth represented query frame follows, conditional on
-- a supplied actual step lemma on the same W. No existence of W or of
-- source firstRecords is asserted here.
include P in
theorem greedyAtEnd3487(q b n T mx cap F W:A.α)
 (hbase:RoundExists3487 A P q b n T mx cap F W A.zero)
 (hstep:∀r,ltP A r mx→RoundExists3487 A P q b n T mx cap F W r→
    RoundExists3487 A P q b n T mx cap F W (A.succ r)):
 RoundExists3487 A P q b n T mx cap F W mx:=
 greedyAll3487 A P _ _ _ _ _ _ _ _ hbase hstep mx (le_refl A C _)

#print axioms greedyEnvExact3487
#print axioms greedyAll3487
#print axioms greedyBase3487
#print axioms greedyAtEnd3487
end ATG.PAResearch.ROOT3487
