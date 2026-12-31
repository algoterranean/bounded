import CopyCells3425
namespace ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C




theorem qBackTable(a v:Nat)(ha:a<4)(hv:v<3):EchoTable 12 a 0 v (if v=2 then 13 else 12) 1 (if v=2 then 1 else 0):=by
 interval_cases a <;> interval_cases v <;> unfold EchoTable <;> decide
include P in
theorem qBackPhysical(ρ:A.Env)(q b n T i e W F mx h h':A.α)
 (v d mv:Nat)(ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hv:v<3)(hd:d<68)(tab:EchoTable 12 3 0 v d 1 mv)
 (hread:QV A P mx n (oneA A) F (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:QFrame A P q b n T i (num M 12) (A.succ n) h mx n (oneA A) F W):
 QFrame A P q b n T (sc M i) (num M d) (A.succ n) h' mx n (oneA A) F W:=by
 have hip:leP A (A.succ n) (sc M n):=by rw [scEq3005 A P];exact le_refl A C _
 have hw:QV A P mx n (oneA A) F (num M 0) (scanH A h (num M 0))=num M 0:=by simp [QV,show num M 0=A.zero by rfl]
 have hh:=echoStep A P ρ q b n T i e W F (A.succ n) (A.succ n) A.zero h' 12 3 0 v d 1 mv (scanH A h) (QV A P mx n (oneA A) F)
   ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) (by decide) (by decide) hv hd tab hf.1 hip
   (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩)) hw
   (by rw [scanHOne A P];exact hread)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by rw [scanHOne A P];exact hm) (zero_le A C _) hf.2
 rw [scanHReplace A h h'] at hh
 exact hh
include P in
theorem qBackData(ρ:A.Env)(q b n T i e W F mx h:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hread:QV A P mx n (oneA A) F (num M 1) (A.succ h)=A.zero∨QV A P mx n (oneA A) F (num M 1) (A.succ h)=num M 1)
 (hf:QFrame A P q b n T i (num M 12) (A.succ n) (A.succ h) mx n (oneA A) F W):
 QFrame A P q b n T (sc M i) (num M 12) (A.succ n) h mx n (oneA A) F W:=by
 rcases hread with hh|hh
 · exact qBackPhysical A P ρ q b n T i e W F mx _ _ 0 12 0 ctx ht (by decide) (by decide) (qBackTable 3 0 (by decide) (by decide)) hh (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf
 · exact qBackPhysical A P ρ q b n T i e W F mx _ _ 1 12 0 ctx ht (by decide) (by decide) (qBackTable 3 1 (by decide) (by decide)) hh (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf
include P in
theorem qBackMarker(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hread:QV A P mx n (oneA A) F (num M 1) (A.succ mx)=num M 2)
 (hf:QFrame A P q b n T i (num M 12) (A.succ n) (A.succ mx) mx n (oneA A) F W):
 QFrame A P q b n T (sc M i) (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W:=
 qBackPhysical A P ρ q b n T i e W F mx _ _ 2 13 1 ctx ht (by decide) (by decide) (qBackTable 3 2 (by decide) (by decide)) hread (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hf
#print axioms qBackTable
#print axioms qBackPhysical
#print axioms qBackData
#print axioms qBackMarker
end ATG.PAResearch.A3425
