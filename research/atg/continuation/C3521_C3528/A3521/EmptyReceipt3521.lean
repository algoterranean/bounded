import EmptySat3521
import PaidReceipt3487
import SetupCost3519
namespace ATG.PAResearch.A3521
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.A3409 ATG.PAResearch.A3457
open ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3519
open ATG.PAResearch.D3428 ATG.PAResearch.D3420 ATG.PAResearch.D3412 ATG.PAResearch.D3404 ATG.PAResearch.ROOT3399
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3443 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331 ATGPaperIIIV0Arith
open Arithmetic (feval)
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem emptySetupPay3521(row:A.α)(hrow:leP A row (grammarSetupBound3443 A P A.zero)):
 leP A (nextRoundTime A row A.zero A.zero) (num M 256):=by
 have hs:=setupCost3519 A P A.zero A.zero (oneA A) (zero_le A C _) (zero_le A C _) (le_refl A C _) (by rw [mul_comm A C,(C).mul0])
 rw [show oneA A=A.succ A.zero from rfl,mul_one A C,mul_one A C] at hs
 rw [terminalTimeExact3479 A P,mul_comm A C A.zero _,(C).mul0,zero_add A C,add_comm A C row _]
 have h:=add_mono_left A C row (num M 18) (num M 3) (le_trans A C _ _ _ hrow hs)
 rw [←numAdd2973 A P] at h
 exact le_trans A C _ _ _ h (numMono2965 A P 21 256 (by decide))

include P in
theorem emptyFrameReceipt3521(ρ:A.Env)(q b T row e W F:A.α)
 (ctx:WidthCtx A P ρ q b A.zero T e W F)
 (hTrace:Eval M (stepEnvI M q b A.zero T A.zero A.zero) (stringsI M e W F) (validNativeTraceFormula .search))
 (hF:@RawHead3331 M F A.zero)
 (hf:ReboundFrame A P q b A.zero T row (num M 13) (A.succ A.zero) (A.succ A.zero) A.zero A.zero F A.zero A.zero W)
 (hPay:leP A (nextRoundTime A row A.zero A.zero) T):
 ∃Z V,ltP A A.zero Z∧leP A Z T∧
   feval E (receiptEnv3428 A q b A.zero Z e V F A.zero F) positiveSearchReceiptD3428:=by
 let finish:=nextRoundTime A row A.zero A.zero
 have hTerm:=nextRoundTerminal A P ρ q b A.zero T row e W F A.zero A.zero F A.zero ctx hPay (zero_le A C _) hf
 have hflag:(M).bit (sStateAt M q b A.zero T finish q) W:=hTerm.1.1
 have hott:(M).bit (sOutLen M q b A.zero T finish A.zero) W:=hTerm.2
 obtain ⟨hl,hm⟩:=emptyMarked3521 A P F hF
 have R:SearchReadback3428 A P q b A.zero T finish W A.zero F:=⟨zero_le A C _,hott,hl,hm,
   fun j hj=>False.elim (not_lt_zero A C _ hj)⟩
 have hb:=prefixFromSearchTrace3420 A P q b A.zero T e W F hTrace
 have hft:leP A finish T:=hPay
 obtain ⟨delta,hd⟩:=hft
 have hdelta:leP A (A.add finish delta) T:=by rw [hd];exact le_refl A C _
 have hq:leP A q (sc M q):=add_ge_left A _ _
 have hR:=readbackFrozen3428 A P q b A.zero T e W F finish delta q A.zero F hb hdelta (le_refl A C _) hq hflag R
 rw [hd] at hR
 have ht:=searchFrozenTail3412 A P q b A.zero T e W F finish delta q hb hdelta (le_refl A C _) hq hflag q (searchStateBound3404 A P q A.zero T q hq)
 have hflag':(M).bit (sStateAt M q b A.zero T (A.add finish delta) q) W:=ht.mp hflag
 rw [hd] at hflag'
 obtain ⟨Z,V,hpos,hZT,hrec,_⟩:=positiveReceiptClip3428 A P q b A.zero T e W F A.zero F hTrace hflag' hR (emptyVal3521 A P F hF)
 exact ⟨Z,V,hpos,hZT,hrec⟩

#print axioms emptySetupPay3521
#print axioms emptyFrameReceipt3521
end ATG.PAResearch.A3521
