import Put3441
import AppendEnd3447
import ClearDefs3455
namespace ATG.PAResearch.A3449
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














theorem callBackTable(v:Nat)(hv:v<3):StillTable 22 0 v (if v=2 then 23 else 22) 0 v 1 (if v=2 then 1 else 0):=by
 interval_cases v <;> unfold StillTable <;> decide

include P in
theorem callBackEcho(ρ:A.Env)(q b n T i e W F mx r a B h h':A.α)(v d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hv:v<3)(hd:d<68)
 (tab:StillTable 22 0 v d 0 v 1 mv)
 (hread:ClearV A P mx n F r a B (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:ClearFrame A P q b n T i (num M 22) (A.succ n) h mx n F r a B A.zero W):
 ClearFrame A P q b n T (sc M i) (num M d) (A.succ n) h' mx n F r a B A.zero W:=by
 have hh:=stillPhysical A P ρ q b n T i e W F 22 0 v d 0 v 1 mv
   (CountH A A.zero h) (CountH A A.zero h') (ClearV A P mx n F r a B) (ClearV A P mx n F r a B)
   ctx ht (by decide) (by decide) hv tab
   (by simp [ClearV,show num M 0=A.zero by rfl])
   (by simpa [CountH,nOneNe A P] using hread)
   (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by simpa [CountH,nOneNe A P] using hm)
   (by intro p hp;constructor
       · intro _;simp [ClearV,show num M 0=A.zero by rfl]
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [CountH,nOneNe A P] using hread
       · intro _;rfl)
   hf
 unfold staticDestV at hh;rw [tab.1,if_pos hd] at hh
 exact hh

include P in
theorem callBackData(ρ:A.Env)(q b n T i e W F mx r a B h:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hr:ClearV A P mx n F r a B (num M 1) (A.succ h)=A.zero∨ClearV A P mx n F r a B (num M 1) (A.succ h)=num M 1)
 (hf:ClearFrame A P q b n T i (num M 22) (A.succ n) (A.succ h) mx n F r a B A.zero W):
 ClearFrame A P q b n T (sc M i) (num M 22) (A.succ n) h mx n F r a B A.zero W:=by
 rcases hr with hh|hh
 · exact callBackEcho A P ρ q b n T i e W F mx r a B _ _ 0 22 0 ctx ht (by decide) (by decide) (callBackTable 0 (by decide)) hh (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf
 · exact callBackEcho A P ρ q b n T i e W F mx r a B _ _ 1 22 0 ctx ht (by decide) (by decide) (callBackTable 1 (by decide)) hh (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf

include P in
theorem callBackMarker(ρ:A.Env)(q b n T i e W F mx r a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hr:ClearV A P mx n F r a B (num M 1) (A.succ mx)=num M 2)
 (hf:ClearFrame A P q b n T i (num M 22) (A.succ n) (A.succ mx) mx n F r a B A.zero W):
 ClearFrame A P q b n T (sc M i) (num M 23) (A.succ n) (A.succ mx) mx n F r a B A.zero W:=
 callBackEcho A P ρ q b n T i e W F mx r a B _ _ 2 23 1 ctx ht (by decide) (by decide) (callBackTable 2 (by decide)) hr (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hf


theorem coreEntryTable:StillTable 23 0 2 67 0 2 1 1:=by unfold StillTable;decide
include P in
theorem actualCoreEntry(ρ:A.Env)(q b n T i e W F mx r a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hr:ClearV A P mx n F r a B (num M 1) (A.succ mx)=num M 2)
 (hf:ClearFrame A P q b n T i (num M 23) (A.succ n) (A.succ mx) mx n F r a B A.zero W):
 ClearFrame A P q b n T (sc M i) (num M 67) (A.succ n) (A.succ mx) mx n F r a B A.zero W:=by
 let h:=A.succ mx
 have hh:=stillPhysical A P ρ q b n T i e W F 23 0 2 67 0 2 1 1
   (CountH A A.zero h) (CountH A A.zero h) (ClearV A P mx n F r a B) (ClearV A P mx n F r a B)
   ctx ht (by decide) (by decide) (by decide) coreEntryTable
   (by simp [ClearV,show num M 0=A.zero by rfl])
   (by simpa [CountH,nOneNe A P,h] using hr)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;constructor
       · intro _;simp [ClearV,show num M 0=A.zero by rfl]
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [CountH,nOneNe A P,h] using hr
       · intro _;rfl)
   hf
 unfold staticDestV at hh;rw [coreEntryTable.1,if_pos (by decide :67<68)] at hh
 exact hh
#print axioms callBackTable
#print axioms callBackEcho
#print axioms callBackData
#print axioms callBackMarker
#print axioms coreEntryTable
#print axioms actualCoreEntry
end ATG.PAResearch.A3449
