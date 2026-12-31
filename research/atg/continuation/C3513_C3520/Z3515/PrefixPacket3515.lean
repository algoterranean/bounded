import MacroBase3507
import MacroBudget3508
import MergedVirtual3499
namespace ATG.PAResearch.Z3515
open ATG.PAResearch.A3377 ATG.PAResearch.D3436 ATG.PAResearch.D3460 ATG.PAResearch.L3253 ATG.PAResearch.L2581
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
theorem macroPaid3515(call i T row Tw:A.α)
 (hi:ltP A i T)
 (hrow:leP A row (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) i)))
 (hpaid:leP A (A.add (A.add call (num M 33)) (A.mul (macroCost3511 A P T) T)) Tw):
 leP A (A.add (macroWriteCap3508 A P row i) (num M 2)) Tw:=by
 apply le_trans A C _ _ _ (macroCapBound3508 A P row i T hi)
 exact macroUniformHorizon3511 A P _ Tw (A.succ i) T _ ((succ_le_lt A C _ _).mpr hi)
   (macroAdvanceBound3511 A P _ _ i row _ hrow (le_refl A C _)) hpaid

include P in
theorem prefixPacket3515(q b E R n Tw e W F mx K U r a B U0 out call T Z i row s h:A.α)(ans:Bool)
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
 obtain ⟨time,rid,V',htime,hrid,hn,hm,hw,hg,hq,hf'⟩:=actualMacroPrefix3508 A P D row (A.add K a) T i Z U0 h ans hrec hi hgrid
   (hgoodRec.shape i (lt_le A _ _ hi)) (hgoodRec.shape (A.succ i) ((succ_le_lt A C _ _).mpr hi))
   ((dynStepExact M q b (A.add K a) T i E Z U0).mp (hgoodRec.step i hi)) hsb
   (by rw [scEq3005 A P];exact hh) hhb hsource hpref hscan
 exact ⟨side,time,rid,V',hside,htime,hpay,hrid,hn,hm,hw,hg,fun p=>(hq p).trans (hqry p),hf'.1,hf'.2.1,hf'.2.2⟩
#print axioms macroPaid3515
#print axioms prefixPacket3515
end ATG.PAResearch.Z3515
