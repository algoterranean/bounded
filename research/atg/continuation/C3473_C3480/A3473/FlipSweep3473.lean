import FlipEcho3473
import CallInductOut3471
namespace ATG.PAResearch.A3473
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3425 ATG.PAResearch.A3433 ATG.PAResearch.A3457 ATG.PAResearch.D3356
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Environment from existing literal call induction: [j,L,q,b,n,T,start,mx,K,U,r,a,B,out,W].
def flipOutMap3473:TS:=fun j=>match j with
 |0=>.var 2|1=>.var 3|2=>.var 4|3=>.var 5|4=>.add (.var 6) (.var 0)
 |5=>coeffT3356 25|6=>.succ (.var 4)|7=>.add (.succ (.succ (.var 7))) (.var 0)
 |8=>.var 7|9=>.var 8|10=>.var 9|11=>.var 10|12=>.var 11|13=>.var 12|14=>.var 13|_=>.var 14
def flipOutD3473:DFormula:=.imp (dle (.var 0) (.var 1)) (substF flipOutMap3473 clearFrameD3455)
def FlipOutCore3473(j q b n T start mx K U r a B out W:A.α):Prop:=
 ClearFrame A P q b n T (A.add start j) (num M 25) (A.succ n) (A.add (queryBase3431 A mx) j) mx K U r a B out W
include P in
theorem flipOutExact3473(j L q b n T start mx K U r a B out W:A.α):
 feval E (Arithmetic.push j (callOutEnv3471 A L q b n T start mx K U r a B out W)) flipOutD3473↔
 (leP A j L→FlipOutCore3473 A P j q b n T start mx K U r a B out W):=by
 unfold flipOutD3473 FlipOutCore3473
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,clearFrameExact3455]
 simp only [flipOutMap3473,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,queryBase3431,callOutEnv3471]
 rfl
include P in
theorem flipOutAll3473(ρ:A.Env)(q b n T start e W F mx K U r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (A.add start (A.add K a)) T)(ho:leP A out T)(hr:leP A r mx)
 (hf:ClearFrame A P q b n T start (num M 25) (A.succ n) (queryBase3431 A mx) mx K U r a B out W):
 ∀j,leP A j (A.add K a)→FlipOutCore3473 A P j q b n T start mx K U r a B out W:=by
 let L:=A.add K a
 let η:=callOutEnv3471 A L q b n T start mx K U r a B out W
 have hb:feval E (Arithmetic.push A.zero η) flipOutD3473:=by
   apply (flipOutExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
   intro _;unfold FlipOutCore3473;rw [(C).add0,(C).add0];exact hf
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) flipOutD3473):feval E (Arithmetic.push (A.succ j) η) flipOutD3473:=by
   apply (flipOutExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j L:=(succ_le_lt A C _ _).mp hj
   have hi:ltP A (A.add start j) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ hlt) hEnd
   have hdata:=clearMergedData3455 A P mx K U r a B j hr hlt
   have hh:=flipEndStep3473 A P ρ q b n T (A.add start j) e W F mx K U r a B out _ ctx hi ho hdata
    ((flipOutExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   rw [←(C).addS,←(C).addS] at hh
   exact hh
 intro j hj
 exact (flipOutExact3473 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C flipOutD3473 η hb hs j) hj

include P in
theorem flipRightMarker3473(mx K U r a B:A.α):
 ClearV A P mx K U r a B (num M 1) (A.add (queryBase3431 A mx) (A.add K a))=num M 2:=by
 rw [←add_assoc A C]
 change ClearV A P mx K U r a B (num M 1) (A.add (appendBase3447 A mx K) a)=num M 2
 rw [clearQuery3455 A P _ _ _ _ _ _ _ _ (nOneNe A P),appendRightMarker3447 A P]

-- Finish the right sweep at the first bit of the reverse close token.
-- Use length succ L to express predecessor of the right delimiter.
def flipSweepTime3473(start K a:A.α):A.α:=A.succ (A.succ (A.add start (A.add K (A.succ a))))
include P in
theorem flipSweep3473(ρ:A.Env)(q b n T start e W F mx K U r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hEnd:leP A (flipSweepTime3473 A start K a) T)
 (ho:leP A out T)(hr:leP A r mx)
 (hf:ClearFrame A P q b n T start (num M 24) (A.succ n) (A.succ mx) mx K U r (A.succ a) B out W):
 ClearFrame A P q b n T (flipSweepTime3473 A start K a) (num M 43) (A.succ n)
   (A.add (queryBase3431 A mx) (A.add K a)) mx K U r (A.succ a) B out W:=by
 have hlast:ltP A (A.add (A.succ start) (A.add K (A.succ a))) T:=by
   rw [succ_add A C]
   exact (succ_le_lt A C _ _).mp hEnd
 have hstart:ltP A start T:=lt_le_trans A C _ _ _ (lt_self_succ A C _) (le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ hlast))
 have h25:=flipStartStep3473 A P ρ q b n T start e W F mx K U r (A.succ a) B out ctx hstart ho hr hf
 have hf25:=flipOutAll3473 A P ρ q b n T (A.succ start) e W F mx K U r (A.succ a) B out ctx (lt_le A _ _ hlast) ho hr h25 (A.add K (A.succ a)) (le_refl A C _)
 unfold FlipOutCore3473 at hf25
 have hmark:=flipRightMarker3473 A P mx K U r (A.succ a) B
 have hpos:A.add (queryBase3431 A mx) (A.add K (A.succ a))=A.succ (A.add (queryBase3431 A mx) (A.add K a)):=by rw [(C).addS,(C).addS]
 rw [hpos] at hmark hf25
 have he:=clearLeft3473 A P ρ q b n T (A.add (A.succ start) (A.add K (A.succ a))) e W F mx K U r (A.succ a) B out _ 25 2 43
    ctx hlast ho (by decide) (by decide) (by decide) flipEndMarker3473 hmark hf25
 unfold flipSweepTime3473
 rw [succ_add A C] at he
 exact he
#print axioms flipOutExact3473
#print axioms flipOutAll3473
#print axioms flipRightMarker3473
#print axioms flipSweep3473
end ATG.PAResearch.A3473
