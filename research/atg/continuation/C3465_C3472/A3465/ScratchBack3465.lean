import ScratchOut3457
import AppendSyntax3447
namespace ATG.PAResearch.A3465
open ATG.PAResearch.A3457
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
theorem scratchBackData(ρ:A.Env)(q b n T i e W F mx K U c a B out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hc:leP A c mx)(hout:leP A out T)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 18) (A.succ n) (A.succ p) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M 18) (A.succ n) p (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W:=by
 have hm:moveI M (A.succ p) p (num M 0):=Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩
 by_cases hle:leP A (A.succ p) c
 · exact scratchEchoOut A P ρ q b n T i e W F mx K U c a B _ _ out 18 1 18 0 ctx ht hc hout ha (by decide) (by decide) (by decide) (strokeBackTable 1 (by decide)) (widthCellOne A P _ _ (succ_pos A C _) hle) hm hf
 · have hn:A.succ p≠A.zero:=by intro he;exact lt_irrefl A C _ (he ▸ succ_pos A C _)
   have hr:widthCell A P c (A.succ p)=A.zero:=by simp [widthCell,hn,hle]
   exact scratchEchoOut A P ρ q b n T i e W F mx K U c a B _ _ out 18 0 18 0 ctx ht hc hout ha (by decide) (by decide) (by decide) (strokeBackTable 0 (by decide)) hr hm hf
include P in
theorem scratchBackMarker(ρ:A.Env)(q b n T i e W F mx K U c a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hc:leP A c mx)(hout:leP A out T)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 18) (A.succ n) A.zero (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M 19) (A.succ n) (A.succ A.zero) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W:=
 scratchEchoOut A P ρ q b n T i e W F mx K U c a B _ _ out 18 2 19 2 ctx ht hc hout ha (by decide) (by decide) (by decide) (strokeBackTable 2 (by decide))
  (by simp [widthCell]) (Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)) hf
include P in
theorem strokeDoneOut(ρ:A.Env)(q b n T i e W F mx K U c a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hc:leP A c mx)(hout:leP A out T)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 19) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M 37) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W:=
 scratchEchoOut A P ρ q b n T i e W F mx K U c a B _ _ out 19 0 37 1 ctx ht hc hout ha (by decide) (by decide) (by decide) strokeDoneTable
  (widthCellBlank A P _) (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hf

#print axioms scratchBackData
#print axioms scratchBackMarker
#print axioms strokeDoneOut
end ATG.PAResearch.A3465
