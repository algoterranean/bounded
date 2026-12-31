import OuterFrame3474
namespace ATG.PAResearch.L3474
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Pay 4L+6 in the old local bound, charge at most 10L globally.
theorem outerBudget3474(i r d L:A.α)(hR:leP A r (A.add i (A.mul (N 10) d)))(hL:ltP A A.zero L):
 leP A (A.add r (A.add (A.mul (N 4) L) (N 6))) (A.add i (A.mul (N 10) (A.add d L))):=by
 have hOne:leP A (N 1) L:=by
   rw [numSucc2973 A P 0,show N 0=A.zero from rfl]
   exact (succ_le_lt A C _ _).mpr hL
 have hSix:=mul_mono_left A C _ _ (N 6) hOne
 rw [←numMul3458 A P] at hSix
 have hloc:leP A (A.add (A.mul (N 4) L) (N 6)) (A.mul (N 10) L):=by
   rw [show N 10=A.add (N 4) (N 6) from (numAdd2973 A P 4 6),add_mul A C]
   exact add_mono_left A C _ _ _ hSix
 apply le_trans A C _ _ _ (add_mono_left A C _ _ r hloc)
 rw [mul_add A C,←add_assoc A C,add_comm A C r (A.mul (N 10) L),add_comm A C (A.add i (A.mul (N 10) d)) (A.mul (N 10) L)]
 exact add_mono_left A C _ _ _ hR

theorem clausePayEq3474(r L:A.α):
 next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L))=A.add r (A.add (A.mul (N 4) L) (N 6)):=by
 rw [next3Add3458 A P,next3Add3458 A P]
 letI : Std.Associative A.add := ⟨add_assoc A C⟩
 letI : Std.Commutative A.add := ⟨add_comm A C⟩
 calc
   _ = A.add r (A.add (A.mul (N 4) L) (A.add (N 3) (N 3))):=by ac_rfl
   _ = _ :=by rw [←numAdd2973 A P]

structure OuterMachine3474(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat) where
 open1:Bool→Bool→Nat
 open2:Bool→Bool→Nat
 outsideBound:∀seen cap,outside seen cap<q
 open1Bound:∀seen cap,open1 seen cap<q
 open2Bound:∀seen cap,open2 seen cap<q
 insideBound:∀cap,inside false cap≤q+1
 openToken:∀seen cap,StdToken3442 raw q b (outside seen cap) (open1 seen cap) (open2 seen cap) (inside false cap) 1 1 1 2 1 2
 clause:ClauseMachine3450 raw q b inside
 close:ClauseCloseCert3450 raw q b inside (outside true)

-- The full legal all-hit clause phase under arbitrary internal PA length.
-- This theorem builds its own represented global clause walk; no future frames.
include P in
theorem outerExecution3474(raw:List Bool)(q b:Nat)(inside outside:Bool→Bool→Nat)
 (F m w width T origin i W:A.α)
 (hGrammar:GlobalRawGrammar M (GlobalRawCode M F m) m)
 (hNames:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    ∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) j a p→ltP A a width)
 (hHit:∀t L,ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L)→
    RawHitI M (RawWindowCode M (GlobalRawCode M F m) t L) (fun j=>(M).bit j w))
 (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
 (hMachine:OuterMachine3474 raw q b inside outside)
 (hWidth:leP A (sc M width) T)
 (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
 (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N (outside false false)) (tokenIp3458 A P A.zero) A.zero)
 (hBudget:leP A (A.add i (A.mul (N 10) m)) T):
 ∃r:A.α,leP A r (A.add i (A.mul (N 10) m))∧
 ∃seen cap:Bool,(seen=true↔m≠A.zero)∧(cap=true↔CapPrefix3474 A P F m m width)∧
 EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (outside seen cap)) (tokenIp3458 A P m) A.zero:=by
 obtain ⟨count,a,z,h0,hEnd,hedges⟩:=outerWalk3474 A P F m hGrammar
 let n:=A.mul (N 3) m
 let ρ:=outerExecEnv3474 A count a z (N q) (N b) n T origin W i width F m
 have hb:feval E (Arithmetic.push A.zero ρ) (outerExecD3474 outside):=by
   apply (outerExecExact3474 A P outside _ count a z (N q) (N b) n T origin W i width F m).mpr
   intro _
   rw [h0]
   refine ⟨i,add_ge_left A _ _,false,false,?_,?_,hBase⟩
   · simp
   · constructor
     · intro h;cases h
     · rintro ⟨s,L,hs,_,_⟩;exact False.elim (not_lt_zero A C s hs)
 have hs(k:A.α)(hk:feval E (Arithmetic.push k ρ) (outerExecD3474 outside)):
   feval E (Arithmetic.push (A.succ k) ρ) (outerExecD3474 outside):=by
   apply (outerExecExact3474 A P outside _ count a z (N q) (N b) n T origin W i width F m).mpr
   intro hle
   have hlt:ltP A k count:=(succ_le_lt A C _ _).mp hle
   let d:=beta E a z k
   obtain ⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩:=(outerExecExact3474 A P outside k count a z (N q) (N b) n T origin W i width F m).mp hk (lt_le A _ _ hlt)
   obtain ⟨L,hAct,hNext⟩:=hedges k hlt
   have hPay:=outerBudget3474 A P i r d L hr hAct.1
   have hEndPay:leP A (A.add i (A.mul (N 10) (A.add d L))) T:=
     le_trans A C _ _ _ (add_mono_left A C _ _ i (mul_mono_left A C _ _ (N 10) hAct.2.1)) hBudget
   have hp:leP A (next3_3442 A P (A.add (next3_3442 A P r) (A.mul (N 4) L))) T:=by
     rw [clausePayEq3474 A P];exact le_trans A C _ _ _ hPay hEndPay
   obtain ⟨r',ip,hit,cap',hh,hc,hrow,hip,hf⟩:=actualClause3474 A P raw q b (outside seen cap) (hMachine.open1 seen cap) (hMachine.open2 seen cap)
     inside (outside true) cap (hMachine.outsideBound seen cap) (hMachine.open1Bound seen cap) (hMachine.open2Bound seen cap) (hMachine.insideBound cap)
     F m d L w width T origin r W (hNames d L hAct.2.2) hAct.2.2 hTrace hMachine.clause hMachine.close hWidth hTape hFrame (hMachine.openToken seen cap) hp
   have hh':hit=true:=hh.mpr (hHit d L hAct.2.2)
   have hCap':cap'=true↔CapPrefix3474 A P F m (A.add d L) width:=
     hc.trans ((or_congr hCap Iff.rfl).trans (capUpdate3474 A P F m d L width hAct).symm)
   rw [hNext]
   refine ⟨r',le_trans A C _ _ _ hrow hPay,true,cap',?_,hCap',?_⟩
   · simp [(C).noZero k]
   · simp only [hh',if_true,hip hh'] at hf
     exact hf
 have hDone:OuterFrame3474 A P outside count m (N q) (N b) n T origin W i width F m:=by
   have hh:=(outerExecExact3474 A P outside count count a z (N q) (N b) n T origin W i width F m).mp
     (expanded_induction A C (outerExecD3474 outside) ρ hb hs count) (le_refl A C _)
   rw [hEnd] at hh;exact hh
 obtain ⟨r,hr,seen,cap,hSeen,hCap,hFrame⟩:=hDone
 have hCount:count=A.zero↔m=A.zero:=by
   constructor
   · intro he
     rw [he,h0] at hEnd;exact hEnd.symm
   · intro hm
     by_contra hne
     have hc:ltP A A.zero count:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hne⟩
     obtain ⟨L,hL,_⟩:=hedges A.zero hc
     rw [h0] at hL
     have hle:=hL.2.1
     change leP A (A.add A.zero L) m at hle
     rw [zero_add A C,hm] at hle
     exact lt_not_le A C _ _ hL.1 hle
 exact ⟨r,hr,seen,cap,hSeen.trans (not_congr hCount),hCap,hFrame⟩

#print axioms outerBudget3474
#print axioms clausePayEq3474
#print axioms outerExecution3474
end ATG.PAResearch.L3474
