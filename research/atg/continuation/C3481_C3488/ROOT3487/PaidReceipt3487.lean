import GreedyReceipt3487
import GreedyLoop3483
namespace ATG.PAResearch.ROOT3487
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.A3457
open ATG.PAResearch.ROOT3479 ATG.PAResearch.Z3483 ATG.PAResearch.D3428 ATG.PAResearch.D3420
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Terminal horizon expressed using the uniform per-round cost supplied
-- by the exact resource-preserving packet, no per-final-row premise.
noncomputable def greedyFinalHorizon3487(base cost mx:A.α):A.α :=
 A.add (A.add base (A.mul cost mx)) (A.add (A.mul mx (num M 2)) (num M 3))

include P in
theorem greedyFinalHorizonPays3487(base cost mx row T:A.α)
 (hrow:leP A row (A.add base (A.mul cost mx)))
 (hT:leP A (greedyFinalHorizon3487 A P base cost mx) T):
 leP A (nextRoundTime A row mx mx) T:=by
 rw [terminalTimeExact3479 A P]
 exact le_trans A C _ _ _
   (addMono3479 A P _ _ _ _ hrow (le_refl A C _)) hT

include P in
theorem fromPaidPacket3487(q b n T W F cap K₀ base cost r row N U:A.α)
 (h:GreedyPacket3483 A P q b n T W F cap K₀ base cost r row N U):
 RoundState3487 A P q b n T (A.succ cap) cap F W r row (A.mul (nv M 3) N) N U:=by
 obtain ⟨hrow,hrT,_,_,hframe,hN,hU,hg,hcap,hsat,hprefix⟩:=h
 exact ⟨hrow,hrT,rfl,hN,hU,hg,hcap,hsat,hprefix,hframe⟩

-- Actual first positive search receipt obtained from the paid final
-- packet, preserving the actual marked emitted assignment.
include P in
theorem paidEndReceipt3487(ρ:A.Env)(q b n T e W F cap N₀ K₀ base cost:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)
 (hTrace:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hF:@RawHead3331 M F N₀)(hN:ltP A A.zero N₀)
 (hcap:MaxName3331 (GlobalRawCode M F N₀) cap)
 (hEnd:GreedyExists3483 A P q b n T W F cap K₀ base cost (A.succ cap))
 (hT:leP A (greedyFinalHorizon3487 A P base cost (A.succ cap)) T):
 ∃Z V w,ltP A A.zero Z∧leP A Z T∧
   feval E (receiptEnv3428 A q b n Z e V F (A.succ cap) w) positiveSearchReceiptD3428∧
   SearchCropGrid3420 A P q b n T Z W V:=by
 obtain ⟨row,N,U,hpacket⟩:=hEnd
 exact greedyEndReceiptFromFrame3487 A P ρ q b n T e W F (A.succ cap) cap N₀ row (A.mul (nv M 3) N) N U
   ctx hTrace rfl hF hN hcap (fromPaidPacket3487 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpacket)
   (greedyFinalHorizonPays3487 A P _ _ _ _ _ hpacket.2.2.1 hT)

-- Complete conditional paid induction-to-receipt interface; no arbitrary
-- PA-model source totality is inferred from merely standard correctness.
include P in
theorem paidLoopReceipt3487(ρ:A.Env)(q b n T e W F cap N₀ K₀ base cost:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)
 (hTrace:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hF:@RawHead3331 M F N₀)(hN:ltP A A.zero N₀)
 (hcap:MaxName3331 (GlobalRawCode M F N₀) cap)
 (hb:GreedyExists3483 A P q b n T W F cap K₀ base cost A.zero)
 (hs:∀r,ltP A r (A.succ cap)→GreedyExists3483 A P q b n T W F cap K₀ base cost r→
   GreedyExists3483 A P q b n T W F cap K₀ base cost (A.succ r))
 (hT:leP A (greedyFinalHorizon3487 A P base cost (A.succ cap)) T):
 ∃Z V w,ltP A A.zero Z∧leP A Z T∧
   feval E (receiptEnv3428 A q b n Z e V F (A.succ cap) w) positiveSearchReceiptD3428∧
   SearchCropGrid3420 A P q b n T Z W V:=
 paidEndReceipt3487 A P ρ q b n T e W F cap N₀ K₀ base cost ctx hTrace hF hN hcap
   (greedyLoop3483 A P _ _ _ _ _ _ _ _ _ _ hb hs (A.succ cap) (le_refl A C _)) hT

#print axioms greedyFinalHorizonPays3487
#print axioms fromPaidPacket3487
#print axioms paidEndReceipt3487
#print axioms paidLoopReceipt3487
end ATG.PAResearch.ROOT3487
