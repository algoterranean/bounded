import FirstCount3433
import CountBridge3439
namespace ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C









theorem toEndTable(v:Nat)(hv:v<3):StillTable 17 0 v (if v=2 then 28 else 17) 0 v 1 (if v=2 then 1 else 2):=by
 interval_cases v <;> unfold StillTable <;> decide

include P in
theorem toEndEcho(ρ:A.Env)(q b n T i e W F mx h h':A.α)(v d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hv:v<3)(hd:d<68)
 (tab:StillTable 17 0 v d 0 v 1 mv)
 (hread:CountV A P mx n F (num M 1) (num M 1) (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:CountFrame A P q b n T i (num M 17) (A.succ n) (num M 2) h mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (sc M i) (num M d) (A.succ n) (num M 2) h' mx n F (num M 1) (num M 1) A.zero W:=by
 have hb:widthCell A P (num M 1) (num M 2)=A.zero:=by rw [numTwoSucc A P];exact widthCellBlank A P _
 have hh:=stillPhysical A P ρ q b n T i e W F 17 0 v d 0 v 1 mv
   (CountH A (num M 2) h) (CountH A (num M 2) h')
   (CountV A P mx n F (num M 1) (num M 1)) (CountV A P mx n F (num M 1) (num M 1))
   ctx ht (by decide) (by decide) hv tab (by simp [CountH,CountV,hb,show num M 0=A.zero by rfl])
   (by simpa [CountH,nOneNe A P] using hread)
   (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by simpa [CountH,nOneNe A P] using hm)
   (by intro p hp;constructor
       · intro he;subst p;simp [CountH,CountV,hb,show num M 0=A.zero by rfl]
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [CountH,nOneNe A P] using hread
       · intro _;rfl)
   hf
 unfold staticDestV at hh
 rw [tab.1,if_pos hd] at hh
 exact hh

include P in
theorem toEndData(ρ:A.Env)(q b n T i e W F mx k:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(hk:ltP A k n)
 (hf:CountFrame A P q b n T i (num M 17) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) k) mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (sc M i) (num M 17) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) (A.succ k)) mx n F (num M 1) (num M 1) A.zero W:=by
 have hr:=countRawPayload3439 A P mx n F (num M 1) (num M 1) k hmx hk
 have hm:moveI M (A.add (queryBase3431 A mx) k) (A.add (queryBase3431 A mx) (A.succ k)) (num M 2):=
   Or.inr (Or.inr ⟨rfl,by rw [(C).addS,scEq3005 A P]⟩)
 by_cases hbit:(M).bit k F
 · exact toEndEcho A P ρ q b n T i e W F mx _ _ 1 17 2 ctx ht (by decide) (by decide) (toEndTable 1 (by decide)) (by simpa [hbit] using hr) hm hf
 · exact toEndEcho A P ρ q b n T i e W F mx _ _ 0 17 2 ctx ht (by decide) (by decide) (toEndTable 0 (by decide)) (by simpa [hbit] using hr) hm hf

include P in
theorem toEndMarker(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)
 (hf:CountFrame A P q b n T i (num M 17) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) n) mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (sc M i) (num M 28) (A.succ n) (num M 2) (A.add (queryBase3431 A mx) n) mx n F (num M 1) (num M 1) A.zero W:=
 toEndEcho A P ρ q b n T i e W F mx _ _ 2 28 1 ctx ht (by decide) (by decide) (toEndTable 2 (by decide))
 (countRightDelimiter3439 A P mx n F (num M 1) (num M 1) hmx)
 (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hf
#print axioms toEndTable
#print axioms toEndEcho
#print axioms toEndData
#print axioms toEndMarker
end ATG.PAResearch.A3441
