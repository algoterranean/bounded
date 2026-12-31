import FirstExit3538
import EmptyToken3410
namespace ATG.PAResearch.L3538
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3338 ATG.PAResearch.L3378 ATG.PAResearch.L3346
open ATG.PAResearch.L3402 ATG.PAResearch.L3386
open ATG.PAResearch.L3514 ATG.PAResearch.L3490 ATG.PAResearch.L3410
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
local notation "J" => num M 4

-- Literal terminal state persistence at arbitrary internal distance.
def frozenD3538:DFormula:=.imp (dle (.var 0) (.var 1))
 (bitD (.var 7) (stateT3346 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 6) (.var 0)) (.var 8)))
def frozenEnv3538(A:Arithmetic.{0})(L q b n T start W st:A.α):A.Env:=
 fun i=>if i=0 then L else if i=1 then q else if i=2 then b else if i=3 then n else
 if i=4 then T else if i=5 then start else if i=6 then W else st
theorem frozenExact3538(k L q b n T start W st:A.α):
 feval E (Arithmetic.push k (frozenEnv3538 A L q b n T start W st)) frozenD3538↔
 (leP A k L→(M).bit (stateAtI M q b n T (A.add start k) st) W):=by
 unfold frozenD3538
 change (feval E _ (dle _ _)→feval E _ (bitD _ _))↔_
 rw [Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact3346 A P];rfl
include P in
theorem terminalPersistsAll3538(q b n T start st e W F L:A.α)
 (hTrace:PrefixGood3253 A P q b n T T e W F)(hEnd:leP A (A.add start L) T)
 (hStB:leP A st (sc M q))(hTerminal:leP A q st)
 (hSt:(M).bit (stateAtI M q b n T start st) W):
 (M).bit (stateAtI M q b n T (A.add start L) st) W:=by
 let ρ:=frozenEnv3538 A L q b n T start W st
 have hb:feval E (Arithmetic.push A.zero ρ) frozenD3538:=
  (frozenExact3538 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>by rw [(C).add0];exact hSt)
 have hStep(k:A.α)(hPrev:feval E (Arithmetic.push k ρ) frozenD3538):
  feval E (Arithmetic.push (A.succ k) ρ) frozenD3538:=by
   apply (frozenExact3538 A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hNow:=(frozenExact3538 A P _ _ _ _ _ _ _ _ _).mp hPrev (lt_le A _ _ hlt)
   have hn:=terminalPersists3410 A P q b n T (A.add start k) st e W F hTrace hi hStB hTerminal hNow
   simpa only [shiftedSucc2989 A P start k] using hn
 exact (frozenExact3538 A P _ _ _ _ _ _ _ _ _).mp
  (expanded_induction A C frozenD3538 ρ hb hStep L) (le_refl A C _)

-- A terminal YES cannot precede an actual later live/reject state.
-- No assumption on the standardness of the time difference.
include P in
theorem noEarlierYes3538(raw:List Bool)(q b s:Nat)(hs:s<q)
 (n T i r W F:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hr:leP A r T)(hOrder:leP A i r)
 (hLater:(M).bit (stateAtI M (num M q) (num M b) n T r (num M s)) W):
 ¬(M).bit (stateAtI M (num M q) (num M b) n T i (num M q)) W:=by
 intro hYes
 obtain ⟨L,hEq⟩:=hOrder
 have hQ:leP A (num M q) (sc M (num M q)):=by rw [scEq3005 A P];exact lt_le A _ _ (lt_self_succ A C _)
 have hFreeze:=terminalPersistsAll3538 A P (num M q) (num M b) n T i (num M q) (embedWord2973 A raw) W F L
  hTrace (by rwa [hEq]) hQ (le_refl A C _) hYes
 rw [hEq] at hFreeze
 obtain ⟨p,_,hu⟩:=(hTrace.shape r hr).1
 have hS:leP A (num M s) (sc M (num M q)):=le_trans A C _ _ _ (lt_le A _ _ (numLt3362 A P s q hs)) hQ
 have he: num M s=num M q:=((hu (num M s) hS).mp hLater).trans ((hu (num M q) hQ).mp hFreeze).symm
 exact (Nat.ne_of_lt hs) ((numEq3370 A P s q).mp he)

-- If an actual later verifier outcome is a CARRY (and hence the
-- candidate is invalid by the historical classifier), its first exit
-- cannot have been YES. Valid-candidate first-CARRY is not inferred.
include P in
theorem invalidFirstExit3538(raw:List Bool)(q b:Nat)(hq:22<q)
 (n T start L k W F:A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hEnd:leP A (A.add start L) T)(hk:leP A k L)
 (hExit:StateIn3514 A P (num M q) (num M b) n T (A.add start k) W [22,q])
 (hLater:(M).bit (stateAtI M (num M q) (num M b) n T (A.add start L) (num M 22)) W):
 (M).bit (stateAtI M (num M q) (num M b) n T (A.add start k) (num M 22)) W:=by
 obtain ⟨d,hd,hSt⟩:=hExit
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
 rcases hd with he|he
 · subst d;exact hSt
 · subst d
   apply False.elim
   have hOrder:leP A (A.add start k) (A.add start L):=add_mono_left A C _ _ start hk
   exact noEarlierYes3538 A P raw q b 22 hq n T (A.add start k) (A.add start L) W F hTrace hEnd hOrder hLater hSt

#print axioms frozenExact3538
#print axioms terminalPersistsAll3538
#print axioms noEarlierYes3538
#print axioms invalidFirstExit3538
end ATG.PAResearch.L3538
