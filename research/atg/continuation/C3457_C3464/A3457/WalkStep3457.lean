import MetaStep3457
namespace ATG.PAResearch.A3457
open ATG.PAResearch.A3449
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

















theorem queryEchoTable(v:Nat)(hv:v<3):EchoTable 16 3 0 v (if v=2 then 17 else 16) 1 2:=by interval_cases v <;> unfold EchoTable <;> decide
theorem endEchoTable(v:Nat)(hv:v<3):EchoTable 17 3 0 v (if v=2 then 28 else 17) 1 (if v=2 then 1 else 2):=by interval_cases v <;> unfold EchoTable <;> decide

include P in
theorem queryWalkEcho(ρ:A.Env)(q b n T i e W F mx K U c out h h':A.α)(s v d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hs:s<67)(hv:v<3)(hd:d<68)(hout:leP A out T)
 (tab:EchoTable s 3 0 v d 1 mv)
 (hRead:CountV A P mx K U c c (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:CountFrame A P q b n T i (num M s) (A.succ n) (A.succ c) h mx K U c c out W):
 CountFrame A P q b n T (sc M i) (num M d) (A.succ n) (A.succ c) h' mx K U c c out W:=by
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 have h0:CountV A P mx K U c c (num M 0) (CountH A (A.succ c) h (num M 0))=num M 0:=by
   simp [CountV,CountH,show num M 0=A.zero by rfl,widthCellBlank A P]
 have hh:=echoStep A P ρ q b n T i e W F (A.succ n) (A.succ n) out h' s 3 0 v d 1 mv
   (CountH A (A.succ c) h) (CountV A P mx K U c c)
   ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht hs (by decide) (by decide) hv hd tab
   hf.1 hip (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)) h0
   (by simpa [CountH,nOneNe A P] using hRead)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) (by simpa [CountH,nOneNe A P] using hm) hout hf.2
 rw [countHReplace A P] at hh
 exact hh

include P in
theorem queryWalkData(ρ:A.Env)(q b n T i e W F mx K U c out h:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hg:ltP A c h)(hm:leP A h mx)
 (hf:CountFrame A P q b n T i (num M 16) (A.succ n) (A.succ c) h mx K U c c out W):
 CountFrame A P q b n T (sc M i) (num M 16) (A.succ n) (A.succ c) (A.succ h) mx K U c c out W:=
 queryWalkEcho A P ρ q b n T i e W F mx K U c out _ _ 16 1 16 2 ctx ht (by decide) (by decide) (by decide) hout
  (queryEchoTable 1 (by decide)) (unconsumedWidth3439 A P mx K U c c h hg hm)
  (Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)) hf
include P in
theorem queryWalkMarker(ρ:A.Env)(q b n T i e W F mx K U c out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hc:leP A c mx)
 (hf:CountFrame A P q b n T i (num M 16) (A.succ n) (A.succ c) (A.succ mx) mx K U c c out W):
 CountFrame A P q b n T (sc M i) (num M 17) (A.succ n) (A.succ c) (queryBase3431 A mx) mx K U c c out W:=
 queryWalkEcho A P ρ q b n T i e W F mx K U c out _ _ 16 2 17 2 ctx ht (by decide) (by decide) (by decide) hout
  (queryEchoTable 2 (by decide)) (countDelimiter3439 A P mx K U c c hc)
  (Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)) hf
include P in
theorem queryEndData(ρ:A.Env)(q b n T i e W F mx K U c out j:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hc:leP A c mx)(hj:ltP A j K)
 (hf:CountFrame A P q b n T i (num M 17) (A.succ n) (A.succ c) (A.add (queryBase3431 A mx) j) mx K U c c out W):
 CountFrame A P q b n T (sc M i) (num M 17) (A.succ n) (A.succ c) (A.add (queryBase3431 A mx) (A.succ j)) mx K U c c out W:=by
 have hr:=countRawPayload3439 A P mx K U c c j hc hj
 have hm:moveI M (A.add (queryBase3431 A mx) j) (A.add (queryBase3431 A mx) (A.succ j)) (num M 2):=
   Or.inr (Or.inr ⟨rfl,by rw [(C).addS,scEq3005 A P]⟩)
 by_cases hb:(M).bit j U
 · exact queryWalkEcho A P ρ q b n T i e W F mx K U c out _ _ 17 1 17 2 ctx ht (by decide) (by decide) (by decide) hout (endEchoTable 1 (by decide)) (by simpa [hb] using hr) hm hf
 · exact queryWalkEcho A P ρ q b n T i e W F mx K U c out _ _ 17 0 17 2 ctx ht (by decide) (by decide) (by decide) hout (endEchoTable 0 (by decide)) (by simpa [hb] using hr) hm hf
include P in
theorem queryEndMarker(ρ:A.Env)(q b n T i e W F mx K U c out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hc:leP A c mx)
 (hf:CountFrame A P q b n T i (num M 17) (A.succ n) (A.succ c) (A.add (queryBase3431 A mx) K) mx K U c c out W):
 CountFrame A P q b n T (sc M i) (num M 28) (A.succ n) (A.succ c) (A.add (queryBase3431 A mx) K) mx K U c c out W:=
 queryWalkEcho A P ρ q b n T i e W F mx K U c out _ _ 17 2 28 1 ctx ht (by decide) (by decide) (by decide) hout
  (endEchoTable 2 (by decide)) (countRightDelimiter3439 A P mx K U c c hc) (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hf
#print axioms queryEchoTable
#print axioms endEchoTable
#print axioms queryWalkEcho
#print axioms queryWalkData
#print axioms queryWalkMarker
#print axioms queryEndData
#print axioms queryEndMarker
end ATG.PAResearch.A3457
