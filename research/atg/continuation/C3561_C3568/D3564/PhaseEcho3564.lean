import Echo3564
import MeasureSyntax3386
namespace ATG.PAResearch.D3564
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3253
open ATG.PAResearch.L3237 ATG.PAResearch.D3532 ATG.PAResearch.D3540 ATG.PAResearch.D3548 ATG.PAResearch.D3556
open ATG.PAResearch.L3386 ATG.PAResearch.L3346 ATG.PAResearch.L3245 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L3338 ATG.PAResearch.L3330
open ATG.TwoSorted PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
-- Uniform phase rows for actual arbitrary internal sweep, not only endpoint.
include P in
theorem allDivideRows3564(l q b n T start e W F j s0 b0:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)
 (hTable:DataTable3540 A P q b e W j parity)
 (hq:ltP A (divState3540 A P j) q)
 (hTime:leP A (A.add start l) T)(hS:leP A (A.add s0 l) T)(hB:leP A (A.add b0 l) T)
 (hInit:SweepCore3540 A P A.zero l q b n T start W (divState3540 A P j) s0 b0 parity):
 ∀k,leP A k l→SweepCore3540 A P k l q b n T start W (divState3540 A P j) s0 b0 parity:=by
 let ρ:=sweepEnv3540 A l q b n T start W (divState3540 A P j) s0 b0
 have hb:feval E (Arithmetic.push A.zero ρ) (sweepD3540 parity):=(sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (sweepD3540 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (sweepD3540 parity):=by
   apply (sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   exact sweepAdvance3540 A P k l q b n T start e W F j s0 b0 parity hTrace hTable hq hlt hTime hS hB
     ((sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (sweepExact3540 A P _ _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (sweepD3540 parity) ρ hb hs k) hk
include P in
theorem allBaseBackRows3564(l q b n T start e W F S m:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:BackTable3548 A P q b e W S)
 (hq:ltP A S q)(hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:BackCore3548 A P A.zero l q b n T start W S m):
 ∀k,leP A k l→BackCore3548 A P k l q b n T start W S m:=by
 let ρ:=backEnv3548 A l q b n T start W S m
 have hb:feval E (Arithmetic.push A.zero ρ) backD3548:=(backExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) backD3548):
   feval E (Arithmetic.push (A.succ k) ρ) backD3548:=by
   apply (backExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   exact baseBackAdvance3548 A P k l q b n T start e W F S m hTrace hTable hq hlt hTime hLM hSize
     ((backExact3548 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (backExact3548 A P _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C backD3548 ρ hb hs k) hk
include P in
theorem allWipeRows3564(x q b n T start e W F S:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:WipeTable3548 A P q b e W S parity)
 (hq:ltP A S q)(hTime:leP A (A.add start x) T)(hSize:leP A x T)
 (hInit:WipeCore3548 A P A.zero x q b n T start W S parity):
 ∀k,leP A k x→WipeCore3548 A P k x q b n T start W S parity:=by
 let ρ:=wipeEnv3548 A x q b n T start W S
 have hb:feval E (Arithmetic.push A.zero ρ) (wipeD3548 parity):=(wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (wipeD3548 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (wipeD3548 parity):=by
   apply (wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k x:=(succ_le_lt A C _ _).mp hle
   exact wipeAdvance3548 A P k x q b n T start e W F S parity hTrace hTable hq hlt hTime hSize
     ((wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (wipeExact3548 A P _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (wipeD3548 parity) ρ hb hs k) hk
include P in
theorem allDestBackRows3564(l q b n T start e W F S m:A.α)(parity:Bool)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:DestBackTable3556 A P q b e W S parity)
 (hq:ltP A S q)(hTime:leP A (A.add start l) T)(hLM:leP A l m)(hSize:leP A (A.succ m) T)
 (hInit:DestBackCore3556 A P A.zero l q b n T start W S m parity):
 ∀k,leP A k l→DestBackCore3556 A P k l q b n T start W S m parity:=by
 let ρ:=destBackEnv3556 A l q b n T start W S m
 have hb:feval E (Arithmetic.push A.zero ρ) (destBackD3556 parity):=(destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mpr (fun _=>hInit)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (destBackD3556 parity)):
   feval E (Arithmetic.push (A.succ k) ρ) (destBackD3556 parity):=by
   apply (destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mpr
   intro hle
   have hlt:ltP A k l:=(succ_le_lt A C _ _).mp hle
   exact destBackAdvance3556 A P k l q b n T start e W F S m parity hTrace hTable hq hlt hTime hLM hSize
     ((destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mp hk (lt_le A _ _ hlt))
 intro k hk
 exact (destBackExact3556 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C (destBackD3556 parity) ρ hb hs k) hk
-- Echo through a whole actual phase including its marker exit:
-- initial and all live phase rows 0..l are checked, l+1 physical steps.
include P in
theorem echoWholePhase3564(l q b n T start e W F j old ip:A.α)(p u:Nat)(hu:u<5)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hTable:EchoTable3564 A P q b e j [p] u)
 (hq:ltP A (roundState3564 A P j p) q)
 (hTime:leP A (A.add start (A.succ l)) T)
 (hStates:∀k,leP A k l→(M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P j p)) W)
 (ho:leP A old T)(hip:leP A ip (sc M n))
 (hh:(M).bit (headAtI M q b n T start (num M u) old) W)
 (hI:(M).bit (inputAtI M q b n T start ip) W):
 EchoCore3564 A P (A.succ l) q b n T start W old ip u:=by
 have hPhase:∀k,ltP A k (A.succ l)→∃p'∈[p],ltP A (roundState3564 A P j p') q∧
   (M).bit (stateAtI M q b n T (A.add start k) (roundState3564 A P j p')) W:=by
   intro k hk
   exact ⟨p,by simp,hq,hStates k ((lt_succ_le A C _ _).mp hk)⟩
 exact actualEchoInterval3564 A P (A.succ l) q b n T start e W F j old ip [p] u hu hTrace hTable hTime hPhase ho hip hh hI _ (le_refl A C _)
-- Transport actual marked unary frame across an already proved echo interval.
def MarkedEchoFrame3564(q b n T row W m head:A.α)(u:Nat):Prop:=
 (M).bit (headAtI M q b n T row (num M u) head) W∧
 (∀p,ltP A p m→ oneBits3346 A P W (cellAtI M q b n T row (num M u) (A.succ p)))∧
 twoBits3346 A P W (cellAtI M q b n T row (num M u) A.zero)∧
 twoBits3346 A P W (cellAtI M q b n T row (num M u) (A.succ m))
include P in
theorem transportMarked3564(k q b n T start W m head ip:A.α)(u:Nat)
 (hm:leP A (A.succ m) T)
 (h:EchoCore3564 A P k q b n T start W head ip u)
 (hFrame:MarkedEchoFrame3564 A P q b n T start W m head u):
 MarkedEchoFrame3564 A P q b n T (A.add start k) W m head u:=by
 obtain ⟨_,hOne,hLeft,hRight⟩:=hFrame
 refine ⟨h.1,?_,?_,?_⟩
 · intro p hp
   have hpt:leP A (A.succ p) T:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr hp)
       (le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hm)
   obtain ⟨h0,h1⟩:=h.2.2 _ hpt
   exact ⟨fun hb=>(hOne p hp).1 (h0.mpr hb),h1.mp (hOne p hp).2⟩
 · obtain ⟨h0,h1⟩:=h.2.2 A.zero (zero_le A C _)
   exact ⟨h0.mp hLeft.1,fun hb=>hLeft.2 (h1.mpr hb)⟩
 · obtain ⟨h0,h1⟩:=h.2.2 _ hm
   exact ⟨h0.mp hRight.1,fun hb=>hRight.2 (h1.mpr hb)⟩
include P in
theorem transportBlank3564(k q b n T start W head ip:A.α)(u:Nat)
 (h:EchoCore3564 A P k q b n T start W head ip u)
 (hBlank:∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T start (num M u) p)):
 (M).bit (headAtI M q b n T (A.add start k) (num M u) head) W∧
 ∀p,leP A p T→zeroBits3548 A P W (cellAtI M q b n T (A.add start k) (num M u) p):=by
 refine ⟨h.1,?_⟩
 intro p hp
 exact (zeroPair3548 A P _ _).mp ((echoPair3564 A P k q b n T start W head ip u p A.zero hp h).mp
   ((zeroPair3548 A P _ _).mpr (hBlank p hp)))
#print axioms allDivideRows3564
#print axioms allBaseBackRows3564
#print axioms allWipeRows3564
#print axioms allDestBackRows3564
#print axioms echoWholePhase3564
#print axioms transportMarked3564
#print axioms transportBlank3564
end ATG.PAResearch.D3564
