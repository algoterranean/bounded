import PrefixPacket3515
import MacroPrefixLower3516
import Repack3515
import StepPay3515
import LiveFields3513
import OutputPrefixInduct3463
namespace ATG.PAResearch.Z3515
open ATG.PAResearch.D3516 ATG.PAResearch.A3377 ATG.PAResearch.D3436 ATG.PAResearch.D3460 ATG.PAResearch.L3253 ATG.PAResearch.L2581
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3444 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3508
open ATG.PAResearch.Z3499 ATG.PAResearch.Z3507 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443 ATG.PAResearch.A3385 ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem prefixPacketLower3515(q b E R n Tw e W F mx K U r a B U0 out call T Z i row s h:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q b E R n Tw e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K a) T A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hcat:MarkedConcat3443 A P K a U B U0)
 (hpaid:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Tw)
 (hr:leP A r mx)(ho:leP A out Tw)
 (hf:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call (num M 67) (A.succ n)
   (A.succ mx) mx K U r a B out W)
 (hi:ltP A i T)
 (hp:MacroPacket3507 A P q b (A.add K a) T Z (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw W mx call out (macroCost3511 A P T) i row s h):
 ∃ (side:Fin 3) (time rid:A.α)(V:A.α→A.α→A.α),
   VirtualSide3444 A (A.add K a) h side.val∧
   leP A row time∧
   leP A time (macroWriteCap3508 A P row i)∧
   leP A (A.add (macroWriteCap3508 A P row i) (num M 2)) Tw∧
   ltP A rid (A.mul (num M 972) q)∧
   nextStateI M q b (A.add K a) T i rid E Z∧
   nextInputI M q b (A.add K a) T i rid h E Z∧workI M q b (A.add K a) T i rid E Z∧
   GridMatches3452 A P q b (A.add K a) T (A.succ i) Z (A.succ (A.succ i)) (V (num M 0))∧
   (∀p,V (num M 1) p=ClearV A P mx K U r a B (num M 1) p)∧
   SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw time
     (coreOrdinal3468 A P q rid side.val 26 0) (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V∧
   (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw time out) W∧
   (∀j,ltP A j out→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call j) W↔
     (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw time j) W)):=by
 obtain ⟨side,V,hside,hgrid,hqry,hframe,hout⟩:=macroReify3507 A P q b _ T Z _ _ n Tw W mx call out _ i row s h K U r a B _ hf.1 hp
 obtain ⟨_,_,hrow,hs,hh,hsb,hhb,_,_,hbits,_⟩:=hp
 obtain ⟨v,hv,hgood,hread,hsource⟩:=mergedVirtualRead3499 A P mx K U r a B U0 h side.val hr hcat hside
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 have hin:inputSymbolI M n (A.succ n) (num M 3) F:=Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)
 let D:ScanData3484 A P:={q:=q,b:=b,E:=E,R:=R,n:=n,T:=Tw,e:=e,W:=W,F:=F,ip:=A.succ n,h:=A.add (A.succ mx) h,k:=out,s:=s,base:=call,side:=side,a:=3,v:=v,V:=V,ctx:=ctx,hs:=hs,ha:=by decide,hv:=hv,hg:=hgood,hIp:=hip,hInput:=hin,hV:=(hqry _).trans hread,hk:=ho}
 have hgoodRec:=prefixFromTrace3269 A P q b (A.add K a) T E Z U0 ((firstRecordExact3229 A P q b (A.add K a) T E Z U0 ans).mp hrec).1
 have hpay:=macroPaid3515 A P call i T row Tw hi hrow hpaid
 have hpref:leP A (macroWriteCap3508 A P row i) Tw:=le_trans A C _ _ _ (add_ge_left A _ _) hpay
 have hscan:scanFrame3484 A P D row 1 0 A.zero:=⟨hframe,hout,hbits⟩
 obtain ⟨time,rid,V',hlo,htime,hrid,hn,hm,hw,hg,hq,hf'⟩:=actualMacroPrefixLower3516 A P D row (A.add K a) T i Z U0 h ans hrec hi hgrid
   (hgoodRec.shape i (lt_le A _ _ hi)) (hgoodRec.shape (A.succ i) ((succ_le_lt A C _ _).mpr hi))
   ((dynStepExact M q b (A.add K a) T i E Z U0).mp (hgoodRec.step i hi)) hsb
   (by rw [scEq3005 A P];exact hh) hhb hsource hpref hscan
 exact ⟨side,time,rid,V',hside,hlo,htime,hpay,hrid,hn,hm,hw,hg,fun p=>(hq p).trans (hqry p),hf'.1,hf'.2.1,hf'.2.2⟩
#print axioms prefixPacketLower3515
end ATG.PAResearch.Z3515

namespace ATG.PAResearch.Z3515
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3444 ATG.PAResearch.D3460 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3508
open ATG.PAResearch.A3513 ATG.PAResearch.Z3499 ATG.PAResearch.Z3507 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443 ATG.PAResearch.A3377 ATG.PAResearch.ROOT3479 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem actualMacroSuccessor3515(q b E R n Tw e W F mx K U r a B U0 out call T Z i:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q b E R n Tw e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K a) T A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hcat:MarkedConcat3443 A P K a U B U0)
 (hpaid:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Tw)
 (hr:leP A r mx)(ho:leP A out Tw)
 (hf:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call (num M 67) (A.succ n)
   (A.succ mx) mx K U r a B out W)
 (hi:ltP A (A.succ i) T)
 (hp:MacroExists3507 A P q b (A.add K a) T Z (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw W mx call out (macroCost3511 A P T) i):
 MacroExists3507 A P q b (A.add K a) T Z (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw W mx call out (macroCost3511 A P T) (A.succ i):=by
 obtain ⟨row,s,h,hpacket⟩:=hp
 have hi0:=lt_trans A C _ _ _ (lt_self_succ A C i) hi
 obtain ⟨side,time,rid,V,hside,hlo,htime,hcap,hrid,hn,hm,hw,hgrid,hq,hframe,hout,hbits⟩:=
   prefixPacketLower3515 A P q b E R n Tw e W F mx K U r a B U0 out call T Z i row s h ans ctx hrec hcat hpaid hr ho hf hi0 hpacket
 obtain ⟨htp,hupper,hTw⟩:=nextPhasePay3515 A P row i T Tw time hi0 htime hcap
 obtain ⟨nxt,z,h',next,he,hz,hzb,hh',hhb',hnext,hf',ho'⟩:=
   liveFields3513 A P q b E R n Tw time e W F mx K U r a B U0 out T i Z rid h side ans V ctx htp hrec hi hn hm hrid hside hr hcat hq hgrid.1 hframe ho hout
 have hle:leP A nxt (A.succ (A.succ time)):=by
   rcases he with h|h <;> rw [h]
   · exact lt_le A _ _ (lt_self_succ A C _)
   · exact le_refl A C _
 have htimeN:leP A time nxt:=by
   rcases he with h|h <;> rw [h]
   · exact lt_le A _ _ (lt_self_succ A C _)
   · exact le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _))
 have hcall:=le_trans A C _ _ _ hpacket.2.1 (le_trans A C _ _ _ hlo htimeN)
 have hnTw:=le_trans A C _ _ _ hle hTw
 have hnCost:=macroBudgetStep3507 A P call (macroCost3511 A P T) i row nxt hpacket.2.2.1 (le_trans A C _ _ _ hle hupper)
 obtain ⟨elapsed,helapsed⟩:=hcall
 have hprefix:=outputPrefixEnd3463 A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call out W elapsed e F ctx.body
   (by rw [helapsed];exact hnTw) ho hf.2
 rw [helapsed] at hprefix
 obtain ⟨_,_,_,_,hpast⟩:=hprefix
 refine ⟨nxt,z,h',repack3515 A P q b (A.add K a) T Z n Tw W mx call out K U r a B (A.succ i) nxt z h' next V hf hnTw ⟨elapsed,helapsed⟩ hnCost hz ?_ hzb hhb' hgrid
   (gridHorizon3515 A P call i T Tw hi0 hpaid) hq hnext hf' ho' hpast⟩
 simpa [scEq3005 A P] using hh'

#print axioms actualMacroSuccessor3515
end ATG.PAResearch.Z3515

namespace ATG.PAResearch.Z3515
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395 ATG.PAResearch.A3401 ATG.PAResearch.D3452 ATG.PAResearch.D3468 ATG.PAResearch.D3444 ATG.PAResearch.D3508
open ATG.PAResearch.Z3507 ATG.PAResearch.ROOT3511 ATG.PAResearch.ROOT3455 ATG.PAResearch.Z3443 ATG.PAResearch.A3377 ATG.PAResearch.ROOT3479
open ATG.TwoSorted PaperI.NativeFormula PaperI.TerminalFormula
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Full literal source-time iteration to the real last phase26.
-- Terminal virtual input movement and cleanup are the separate A3513
-- theorem on the exact actual selected rank row and nextInput fields.
include P in
theorem actualLastMacro3515(q b E R n Tw e W F mx K U r a B U0 out call T Z:A.α)(ans:Bool)
 (ctx:CoreCtx3452 A P q b E R n Tw e W F)
 (hrec:Eval M (stepEnvI M q b (A.add K a) T A.zero A.zero) (stringsI M E Z U0) (firstRecord ans))
 (hcat:MarkedConcat3443 A P K a U B U0)
 (hpaid:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Tw)
 (hr:leP A r mx)(ho:leP A out Tw)
 (hf:ClearFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call (num M 67) (A.succ n)
   (A.succ mx) mx K U r a B out W):
 ∃i elapsed rid h, ∃side:Fin 3,∃V:A.α→A.α→A.α,
   T=A.succ i∧
   leP A elapsed (A.add (num M 33) (A.mul (macroCost3511 A P T) T))∧
   ltP A (A.succ (A.add call elapsed)) Tw∧
   VirtualSide3444 A (A.add K a) h side.val∧
   ltP A rid (A.mul (num M 972) q)∧
   nextStateI M q b (A.add K a) T i rid E Z∧
   nextInputI M q b (A.add K a) T i rid h E Z∧
   GridMatches3452 A P q b (A.add K a) T T Z (A.succ T) (V (num M 0))∧
   (∀p,V (num M 1) p=ClearV A P mx K U r a B (num M 1) p)∧
   SFrame A P (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw (A.add call elapsed)
     (coreOrdinal3468 A P q rid side.val 26 0) (A.succ n) W (cursorHeads3468 A A.zero (A.add (A.succ mx) h)) V∧
   (M).bit (sOutLen M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw (A.add call elapsed) out) W∧
   (∀j,ltP A j out→((M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw call j) W↔
     (M).bit (sOutBit M (wrapQ A P q) ((M).length (A.succ (wrapQ A P q))) n Tw (A.add call elapsed) j) W)):=by
 have hbpay:=le_trans A C _ _ _ (add_ge_left A _ _) hpaid
 have hb:=macroInit3507 A P q b E R n Tw e W F mx K U r a B U0 out call T Z (macroCost3511 A P T) ans ctx hrec hbpay hr ho hf
 obtain ⟨i,hpred,⟨row,s,h,hpk⟩⟩:=macroLast3507 A P q b (A.add K a) T E Z U0 _ _ n Tw W mx call out (macroCost3511 A P T) ans hrec hb
   (fun j hj hp=>actualMacroSuccessor3515 A P q b E R n Tw e W F mx K U r a B U0 out call T Z j ans ctx hrec hcat hpaid hr ho hf hj hp)
 have hi:ltP A i T:=hpred ▸ lt_self_succ A C i
 obtain ⟨side,time,rid,V,hside,hlo,htime,hcap,hrid,hn,hm,hw,hgrid,hq,hf',hout,hbits⟩:=
   prefixPacketLower3515 A P q b E R n Tw e W F mx K U r a B U0 out call T Z i row s h ans ctx hrec hcat hpaid hr ho hf hi hpk
 obtain ⟨hpay,hup,hTw⟩:=nextPhasePay3515 A P row i T Tw time hi htime hcap
 have hupper:leP A time (A.add row (macroCost3511 A P T)):=le_trans A C _ _ _ (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ (lt_self_succ A C _))) hup
 have htotal:=macroBudgetStep3507 A P call (macroCost3511 A P T) i row time hpk.2.2.1 hupper
 rw [←hpred,add_assoc A C] at htotal
 obtain ⟨elapsed,he⟩:=le_trans A C _ _ _ hpk.2.1 hlo
 rw [←he] at htotal hpay hf' hout hbits
 have hElapsed:=add_le_cancel_left A C _ _ call htotal
 rw [←hpred] at hgrid
 exact ⟨i,elapsed,rid,h,side,V,hpred,hElapsed,hpay,hside,hrid,hn,hm,hgrid,hq,hf',hout,hbits⟩
#print axioms actualLastMacro3515
end ATG.PAResearch.Z3515

