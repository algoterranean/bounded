import FirstCount3433
import CountBridge3439
import AppendEnd3447
namespace ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C











theorem strokeBackTable(w:Nat)(hw:w<3):StillTable 18 w 0 (if w=2 then 19 else 18) w 0 (if w=2 then 2 else 0) 1:=by
 interval_cases w <;> unfold StillTable <;> decide
theorem strokeOneTable:StillTable 19 1 0 34 1 0 2 1:=by unfold StillTable;decide
theorem strokeDoneTable:StillTable 19 0 0 37 0 0 1 1:=by unfold StillTable;decide
include P in
theorem scratchEcho(ρ:A.Env)(q b n T i e W F mx a B h0 h0':A.α)(s w d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(ha:ltP A A.zero a)
 (hs:s<67)(hw:w<3)(hd:d<68)(tab:StillTable s w 0 d w 0 mv 1)
 (hread:widthCell A P (num M 1) h0=num M w)
 (hm:moveI M h0 h0' (num M mv))
 (hf:AppendFrame A P q b n T i (num M s) (A.succ n) h0 (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M d) (A.succ n) h0' (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W:=by
 let h:=A.add (appendBase3447 A mx n) a
 let V:=AppendV A P mx n F (num M 1) (num M 1) a B A.zero
 have hv:V (num M 1) h=num M 0:=appendLaterEnd3447 A P mx n F (num M 1) (num M 1) a B hmx ha
 have hh:=stillPhysical A P ρ q b n T i e W F s w 0 d w 0 mv 1
   (CountH A h0 h) (CountH A h0' h) V V ctx ht hs hw (by decide) tab
   (by simpa [V,CountH,AppendV] using hread)
   (by simpa [CountH,nOneNe A P] using hv)
   (by simpa [CountH] using hm)
   (by simp [CountH,nOneNe A P];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;constructor
       · intro he;subst p;simpa [V,CountH,AppendV] using hread
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [CountH,nOneNe A P] using hv
       · intro _;rfl)
   hf
 unfold staticDestV at hh;rw [tab.1,if_pos hd] at hh
 exact hh

include P in
theorem strokeBackFirst(ρ:A.Env)(q b n T i e W F mx a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 18) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 18) (A.succ n) (num M 1) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W:=
 scratchEcho A P ρ q b n T i e W F mx a B _ _ 18 0 18 0 ctx ht hmx ha (by decide) (by decide) (by decide) (strokeBackTable 0 (by decide))
 (by rw [numTwoSucc A P];exact widthCellBlank A P _) (Or.inl ⟨rfl,Or.inr (by rw [numTwoSucc A P,scEq3005 A P])⟩) hf

include P in
theorem strokeBackSecond(ρ:A.Env)(q b n T i e W F mx a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 18) (A.succ n) (num M 1) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 18) (A.succ n) A.zero (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W:=
 scratchEcho A P ρ q b n T i e W F mx a B _ _ 18 1 18 0 ctx ht hmx ha (by decide) (by decide) (by decide) (strokeBackTable 1 (by decide))
 (widthCellOne A P _ _ (numeralLt A P 0 1 (by decide)) (le_refl A C _))
 (Or.inl ⟨rfl,Or.inr (by rw [numOneSucc A P,scEq3005 A P])⟩) hf

include P in
theorem strokeBackMarker(ρ:A.Env)(q b n T i e W F mx a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 18) (A.succ n) A.zero (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 19) (A.succ n) (num M 1) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W:=
 scratchEcho A P ρ q b n T i e W F mx a B _ _ 18 2 19 2 ctx ht hmx ha (by decide) (by decide) (by decide) (strokeBackTable 2 (by decide))
 (by simp [widthCell]) (Or.inr (Or.inr ⟨rfl,by rw [numOneSucc A P,scEq3005 A P]⟩)) hf

include P in
theorem strokeOne(ρ:A.Env)(q b n T i e W F mx a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 19) (A.succ n) (num M 1) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 34) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W:=
 scratchEcho A P ρ q b n T i e W F mx a B _ _ 19 1 34 2 ctx ht hmx ha (by decide) (by decide) (by decide) strokeOneTable
 (widthCellOne A P _ _ (numeralLt A P 0 1 (by decide)) (le_refl A C _))
 (Or.inr (Or.inr ⟨rfl,by rw [numTwoSucc A P,scEq3005 A P]⟩)) hf

include P in
theorem strokeDone(ρ:A.Env)(q b n T i e W F mx a B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)(ha:ltP A A.zero a)
 (hf:AppendFrame A P q b n T i (num M 19) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 37) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) a) mx n F (num M 1) (num M 1) a B A.zero A.zero W:=
 scratchEcho A P ρ q b n T i e W F mx a B _ _ 19 0 37 1 ctx ht hmx ha (by decide) (by decide) (by decide) strokeDoneTable
 (by rw [numTwoSucc A P];exact widthCellBlank A P _) (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hf
#print axioms strokeBackTable
#print axioms strokeOneTable
#print axioms strokeDoneTable
#print axioms scratchEcho
#print axioms strokeBackFirst
#print axioms strokeBackSecond
#print axioms strokeBackMarker
#print axioms strokeOne
#print axioms strokeDone
end ATG.PAResearch.A3441
