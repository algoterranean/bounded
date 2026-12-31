import RoundInduct3487
import FinalBudget3479
import Success3428
namespace ATG.PAResearch.ROOT3487
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.A3457
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3479
open ATG.PAResearch.ROOT3463 ATG.PAResearch.Z3467 ATG.PAResearch.D3428
open ATG.PAResearch.D3420 ATG.PAResearch.D3412 ATG.PAResearch.D3404 ATG.PAResearch.ROOT3399
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- The last actual greedy frame, paid terminal metadata walk, and full
-- archived valid history yield an actual positive first-terminal receipt
-- with the real emitted satisfying assignment. No arbitrary witness
-- is substituted. Existence of the last frame is a separate premise.
include P in
theorem greedyEndReceiptFromFrame3487(ρ:A.Env)(q b n T e W F mx cap N₀ row K N U:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)
 (hTrace:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hmx:mx=A.succ cap)(hF:@RawHead3331 M F N₀)(hN:ltP A A.zero N₀)
 (hcap:MaxName3331 (GlobalRawCode M F N₀) cap)
 (hstate:RoundState3487 A P q b n T mx cap F W mx row K N U)
 (hp:leP A (nextRoundTime A row mx mx) T):
 ∃Z V w,ltP A A.zero Z∧leP A Z T∧
   feval E (receiptEnv3428 A q b n Z e V F mx w) positiveSearchReceiptD3428∧
   SearchCropGrid3420 A P q b n T Z W V:=by
 obtain ⟨hrow,hout,_,_,_,_,_,hsat,hpref,hframe⟩:=hstate
 let finish:=nextRoundTime A row mx mx
 let duration:=A.add (A.mul mx (num M 2)) (num M 3)
 have hfinish:finish=A.add row duration:=terminalTimeExact3479 A P row mx
 have hft:leP A finish T:=hp
 have hTerm:=nextRoundTerminal A P ρ q b n T row e W F mx K U mx ctx hp hout hframe
 have hflag:(M).bit (sStateAt M q b n T finish q) W:=hTerm.1.1
 have hott:(M).bit (sOutLen M q b n T finish mx) W:=hTerm.2
 have hb:=prefixFromSearchTrace3420 A P q b n T e W F hTrace
 have pref':OutPrefixSem3467 A P q b n T finish W mx U F:=by
   rw [hfinish]
   exact prefixSemRetained3467 A P q b n T row mx W duration e F U ctx.hBody
     (hfinish ▸ hft) hout hframe.2 hpref
 have hs:=hb.shape finish hft
 obtain ⟨w,R,hval⟩:=finalPrefixPhysicalVal3467 A P q b n T finish W F N₀ cap U hF hN hcap
   (hmx ▸ pref') hsat hs.2.2.2 (hmx ▸ hout) (hmx ▸ hott)
 rw [←hmx] at R
 obtain ⟨delta,hd⟩:=hft
 have hdelta:leP A (A.add finish delta) T:=by rw [hd];exact le_refl A C _
 have hq:leP A q (sc M q):=add_ge_left A _ _
 have hR:=readbackFrozen3428 A P q b n T e W F finish delta q mx w hb hdelta (le_refl A C _) hq hflag R
 rw [hd] at hR
 have ht:=searchFrozenTail3412 A P q b n T e W F finish delta q hb hdelta (le_refl A C _) hq hflag q (searchStateBound3404 A P q n T q hq)
 have hf:(M).bit (sStateAt M q b n T (A.add finish delta) q) W:=ht.mp hflag
 rw [hd] at hf
 obtain ⟨Z,V,hpos,hZ,hrec,S⟩:=positiveReceiptClip3428 A P q b n T e W F mx w hTrace hf hR hval
 exact ⟨Z,V,w,hpos,hZ,hrec,S⟩

-- Weaker resource-free existential formulation retained as a bridge.
include P in
theorem greedyEndReceipt3487(ρ:A.Env)(q b n T e W F mx cap N₀:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)
 (hTrace:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hmx:mx=A.succ cap)(hF:@RawHead3331 M F N₀)(hN:ltP A A.zero N₀)
 (hcap:MaxName3331 (GlobalRawCode M F N₀) cap)
 (hEnd:RoundExists3487 A P q b n T mx cap F W mx)
 (hPay:∀row K N U,RoundState3487 A P q b n T mx cap F W mx row K N U→
    leP A (nextRoundTime A row mx mx) T):
 ∃Z V w,ltP A A.zero Z∧leP A Z T∧
   feval E (receiptEnv3428 A q b n Z e V F mx w) positiveSearchReceiptD3428∧
   SearchCropGrid3420 A P q b n T Z W V:=by
 obtain ⟨row,K,N,U,hstate⟩:=hEnd
 exact greedyEndReceiptFromFrame3487 A P ρ q b n T e W F mx cap N₀ row K N U ctx hTrace hmx hF hN hcap hstate
    (hPay row K N U hstate)

-- Complete *conditional* induction-to-receipt assembly. The local step
-- must be universally proved on actual frames of the same W, rather
-- than presumed from an algorithm's standard correctness.
include P in
theorem greedyInductReceipt3487(ρ:A.Env)(q b n T e W F mx cap N₀:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)
 (hTrace:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hmx:mx=A.succ cap)(hF:@RawHead3331 M F N₀)(hN:ltP A A.zero N₀)
 (hcap:MaxName3331 (GlobalRawCode M F N₀) cap)
 (hbase:RoundExists3487 A P q b n T mx cap F W A.zero)
 (hstep:∀r,ltP A r mx→RoundExists3487 A P q b n T mx cap F W r→
   RoundExists3487 A P q b n T mx cap F W (A.succ r))
 (hPay:∀row K N U,RoundState3487 A P q b n T mx cap F W mx row K N U→
    leP A (nextRoundTime A row mx mx) T):
 ∃Z V w,ltP A A.zero Z∧leP A Z T∧
   feval E (receiptEnv3428 A q b n Z e V F mx w) positiveSearchReceiptD3428∧
   SearchCropGrid3420 A P q b n T Z W V:=
 greedyEndReceipt3487 A P ρ q b n T e W F mx cap N₀ ctx hTrace hmx hF hN hcap
   (greedyAtEnd3487 A P _ _ _ _ _ _ _ _ hbase hstep) hPay

#print axioms greedyEndReceiptFromFrame3487
#print axioms greedyEndReceipt3487
#print axioms greedyInductReceipt3487
end ATG.PAResearch.ROOT3487
