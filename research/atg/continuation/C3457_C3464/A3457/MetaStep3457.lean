import MetaCells3457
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
















theorem metaEchoTable(v:Nat)(hv:v<3):EchoTable 14 3 0 v (if v=2 then 15 else 14) 1 (if v=2 then 2 else 0):=by
 have h:=metaTable v hv
 exact h

include P in
theorem countHReplace(h0 h h':A.α):replaceHead A (CountH A h0 h) h'=CountH A h0 h':=by
 funext j;by_cases hj:j=A.zero <;> simp [replaceHead,CountH,hj]

include P in
theorem metaEchoOut(ρ:A.Env)(q b n T i e W F mx k U r out h h':A.α)(v d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hv:v<3)(hd:d<68)(hout:leP A out T)
 (tab:EchoTable 14 3 0 v d 1 mv)
 (hread:CountV A P mx k U A.zero r (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:CountFrame A P q b n T i (num M 14) (A.succ n) (num M 1) h mx k U A.zero r out W):
 CountFrame A P q b n T (sc M i) (num M d) (A.succ n) (num M 1) h' mx k U A.zero r out W:=by
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 have h0:CountV A P mx k U A.zero r (num M 0) (CountH A (num M 1) h (num M 0))=num M 0:=by
   simp [CountV,CountH,show num M 0=A.zero by rfl,numOneSucc A P,widthCellBlank A P]
 have hh:=echoStep A P ρ q b n T i e W F (A.succ n) (A.succ n) out h' 14 3 0 v d 1 mv
   (CountH A (num M 1) h) (CountV A P mx k U A.zero r)
   ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) (by decide) (by decide) hv hd tab
   hf.1 hip (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)) h0
   (by simpa [CountH,nOneNe A P] using hread)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) (by simpa [CountH,nOneNe A P] using hm) hout hf.2
 rw [countHReplace A P] at hh
 exact hh

include P in
theorem metaLeftOut(ρ:A.Env)(q b n T i e W F mx k U r out p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hm:leP A (A.succ p) mx)(hout:leP A out T)
 (hf:CountFrame A P q b n T i (num M 14) (A.succ n) (num M 1) (A.succ p) mx k U A.zero r out W):
 CountFrame A P q b n T (sc M i) (num M 14) (A.succ n) (num M 1) p mx k U A.zero r out W:=by
 rcases metadataData A P mx k U A.zero r (A.succ p) (succ_pos A C _) hm with hr|hr
 · exact metaEchoOut A P ρ q b n T i e W F mx k U r out _ _ 0 14 0 ctx ht (by decide) (by decide) hout (metaEchoTable 0 (by decide)) hr (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf
 · exact metaEchoOut A P ρ q b n T i e W F mx k U r out _ _ 1 14 0 ctx ht (by decide) (by decide) hout (metaEchoTable 1 (by decide)) hr (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf

include P in
theorem metaMarkerOut(ρ:A.Env)(q b n T i e W F mx k U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)
 (hf:CountFrame A P q b n T i (num M 14) (A.succ n) (num M 1) A.zero mx k U A.zero r out W):
 CountFrame A P q b n T (sc M i) (num M 15) (A.succ n) (num M 1) (num M 1) mx k U A.zero r out W:=
 metaEchoOut A P ρ q b n T i e W F mx k U r out _ _ 2 15 2 ctx ht (by decide) (by decide) hout (metaEchoTable 2 (by decide))
 (metadataOrigin A P mx k U A.zero r) (Or.inr (Or.inr ⟨rfl,by rw [numOneSucc A P,scEq3005 A P]⟩)) hf
#print axioms metaEchoTable
#print axioms countHReplace
#print axioms metaEchoOut
#print axioms metaLeftOut
#print axioms metaMarkerOut
end ATG.PAResearch.A3457
