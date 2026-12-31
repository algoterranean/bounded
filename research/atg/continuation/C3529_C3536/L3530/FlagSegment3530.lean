import FlagSyntax3530
import CapPrefix3530
namespace ATG.PAResearch.L3530
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3522
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P
local notation "J" => num M 0

include P in
theorem flagQuietSegment3530(raw:List Bool)(q b s:Nat)(hs:s<q)
 (n T start L W F h:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hh:leP A h T)
 (hStates:∀k,ltP A k L→(M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M s)) W)
 (hBase:FlagZero3530 A P (num M q) (num M b) n T start W h)
 (hTable:StdFlagQuiet3530 raw q b s):
 FlagZero3530 A P (num M q) (num M b) n T (A.add start L) W h:=by
 let ρ:=flagEnv3530 A L (num M q) (num M b) n T start W h
 have hb:feval E (Arithmetic.push A.zero ρ) flagD3530:=
  (flagExact3530 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];exact hBase)
 have hStep(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) flagD3530):
  feval E (Arithmetic.push (A.succ k) ρ) flagD3530:=by
   apply (flagExact3530 A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have h:=flagQuietRow3530 A P raw q b s hs n T (A.add start k) W F h hTrace hi hh (hStates k hlt)
     ((flagExact3530 A P _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt)) hTable
   simpa only [shiftedSucc2989 A P] using h
 exact (flagExact3530 A P _ _ _ _ _ _ _ _ _).mp
  (expanded_induction A C flagD3530 ρ hb hStep L) (le_refl A C _)

-- Actual spent cap status5 carries flag0, not the exhaustion flag1.
include P in
theorem spentFlag3530(raw:List Bool)(q b:Nat)(hq:14<q)
 (n T start W F ip total fh:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:ltP A (seekRow3530 A start total) T)(hip:leP A ip (sc M n))(hSize:leP A (sc M total) T)
 (hFH:leP A fh T)
 (hTape:CapTape3522 A P (num M q) (num M b) n T start W total A.zero)
 (hBase:CapEcho3522 A P (num M q) (num M b) n T start start W (num M 8) ip (sc M total))
 (hFlag:FlagZero3530 A P (num M q) (num M b) n T start W fh)
 (hTable:StdCapConsume3522 raw q b)
 (hFlag8:StdFlagQuiet3530 raw q b 8)(hFlag10:StdFlagQuiet3530 raw q b 10):
 FlagZero3530 A P (num M q) (num M b) n T (A.succ (seekRow3530 A start total)) W fh:=by
 have hi:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
  (le_trans A C _ _ _ (add_ge_left A (A.succ start) total) (lt_le A _ _ hEnd))
 have h1:=flagQuietRow3530 A P raw q b 8 (by omega) n T start W F fh hTrace hi hFH hBase.1 hFlag hFlag8
 have hSt(k:A.α)(hk:ltP A k (A.succ total)):
  (M).bit (stateAtI M (num M q) (num M b) n T (A.add (A.succ start) k) (num M 10)) W:=by
   obtain ⟨p,_,hf⟩:=capPrefixLeft3530 A P raw q b hq n T start W F ip total A.zero total k hTrace
     (by simpa only [seekRow3530,scEq3005 A P] using lt_le A _ _ hEnd) hip hSize ((C).add0 _) hTape hBase hTable
     ((lt_succ_le A C _ _).mp hk)
   simpa only [scEq3005 A P] using hf.1
 have hRow:A.add (A.succ start) (A.succ total)=A.succ (seekRow3530 A start total):=by rw [(C).addS];rfl
 have hFinal:=flagQuietSegment3530 A P raw q b 10 (by omega) n T (A.succ start) (A.succ total) W F fh hTrace
  (by rw [hRow];exact (succ_le_lt A C _ _).mpr hEnd) hFH hSt (by simpa only [scEq3005 A P] using h1) hFlag10
 simpa only [hRow] using hFinal

#print axioms flagQuietSegment3530
#print axioms spentFlag3530
end ATG.PAResearch.L3530
