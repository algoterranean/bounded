import ScratchOut3457
import PutOut3457
namespace ATG.PAResearch.A3457
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C












include P in
theorem variableStrokeMacro(ρ:A.Env)(q b n T i e W F mx K U c j a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hpay:ltP A (sc M (sc M (sc M i))) T)
 (hc:leP A c mx)(hout:leP A out T)(hj:ltP A j c)(ha:ltP A A.zero a)
 (h0:(M).bit a B)(h1:¬(M).bit (A.succ a) B)(h2:¬(M).bit (A.succ (A.succ a)) B)
 (hf:AppendFrame A P q b n T i (num M 19) (A.succ n) (A.succ j) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M (sc M (sc M (sc M i)))) (num M 19) (A.succ n) (A.succ (A.succ j)) (A.add (appendBase3447 A mx K) (A.succ (A.succ (A.succ a)))) mx K U c c (A.succ (A.succ (A.succ a))) B A.zero out W:=by
 have hs(x:A.α):ltP A x (sc M x):=by rw [scEq3005 A P];exact lt_self_succ A C _
 have ht2:=lt_trans A C _ _ _ (hs (sc M (sc M i))) hpay
 have ht1:=lt_trans A C _ _ _ (hs (sc M i)) ht2
 have ht0:=lt_trans A C _ _ _ (hs i) ht1
 have hr:=widthCellOne A P (A.succ j) c (succ_pos A C _) ((succ_le_lt A C _ _).mpr hj)
 have ha0:=scratchEchoOut A P ρ q b n T i e W F mx K U c a B (A.succ j) (A.succ (A.succ j)) out 19 1 34 2 ctx ht0 hc hout ha (by decide) (by decide) (by decide) strokeOneTable hr
   (Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)) hf
 have ha1:=putAnyOut A P ρ q b n T (sc M i) e W F mx K U c a B (A.succ (A.succ j)) out 34 ctx ht1 hout hc (by decide) (by decide) (by simp [h0,putBit]) ha0
 have ha2:=putAnyOut A P ρ q b n T (sc M (sc M i)) e W F mx K U c (A.succ a) B (A.succ (A.succ j)) out 35 ctx ht2 hout hc (by decide) (by decide) (by simp [h1,putBit,show num M 0=A.zero by rfl]) ha1
 exact putAnyOut A P ρ q b n T (sc M (sc M (sc M i))) e W F mx K U c (A.succ (A.succ a)) B (A.succ (A.succ j)) out 36 ctx hpay hout hc (by decide) (by decide) (by simp [h2,putBit,show num M 0=A.zero by rfl]) ha2
#print axioms variableStrokeMacro
end ATG.PAResearch.A3457
