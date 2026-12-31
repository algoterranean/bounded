import MetaCells3457
import StaticOut3463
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
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

















-- Every consumed slot is traversed by the original count state, and
-- writes one scratch stroke. The last positive slot changes r as well.
include P in
theorem countGrowOut(ρ:A.Env)(q b n T i e W F mx K U j r r' out:A.α)(v d:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hv:v<3)(hd:d<68)
 (tab:StillTable 15 0 v d 1 0 2 2)
 (hread:CountV A P mx K U j r (num M 1) (A.succ j)=num M v)
 (hUpdate:∀p,(p=A.succ j→CountV A P mx K U (A.succ j) r' (num M 1) p=A.zero)∧
 (p≠A.succ j→CountV A P mx K U (A.succ j) r' (num M 1) p=CountV A P mx K U j r (num M 1) p))
 (hf:CountFrame A P q b n T i (num M 15) (A.succ n) (A.succ j) (A.succ j) mx K U j r out W):
 CountFrame A P q b n T (sc M i) (num M d) (A.succ n) (A.succ (A.succ j)) (A.succ (A.succ j)) mx K U (A.succ j) r' out W:=by
 let h:=A.succ j
 let H0:=CountH A h h
 let H1:=CountH A (A.succ h) (A.succ h)
 have hm:∀t,moveI M (H0 t) (H1 t) (num M 2):=by
   intro t;unfold H0 H1 CountH;split_ifs <;> exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out 15 0 v d 1 0 2 2 H0 H1
   (CountV A P mx K U j r) (CountV A P mx K U (A.succ j) r')
   ctx ht (by decide) (by decide) hv tab
   (by simp [H0,CountH,CountV,h,widthCellBlank A P,show num M 0=A.zero by rfl])
   (by simpa [H0,CountH,h,nOneNe A P] using hread)
   (hm A.zero) (hm (num M 1))
   (by intro p hp;simpa [H0,CountH,CountV,h] using scratchGrow3439 A P j p)
   (by intro p hp;simpa [H0,CountH,h,nOneNe A P,show num M 0=A.zero by rfl] using hUpdate p)
   hout hf
 unfold staticDestV at hh;rw [tab.1,if_pos hd] at hh
 exact hh

include P in
theorem countZeroOut(ρ:A.Env)(q b n T i e W F mx K U j r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hj:ltP A j r)
 (hf:CountFrame A P q b n T i (num M 15) (A.succ n) (A.succ j) (A.succ j) mx K U j r out W):
 CountFrame A P q b n T (sc M i) (num M 15) (A.succ n) (A.succ (A.succ j)) (A.succ (A.succ j)) mx K U (A.succ j) r out W:=by
 have hp:leP A (A.succ j) r:=(succ_le_lt A C _ _).mpr hj
 have hn:A.succ j≠A.zero:=by intro he;exact lt_irrefl A C _ (he ▸ succ_pos A C _)
 have hr:=consumedWidth3439 A P mx K U j r (A.succ j) hn hp
 apply countGrowOut A P ρ q b n T i e W F mx K U j r r out 0 15 ctx ht hout (by decide) (by decide) (countTableZero A P) hr _ hf
 intro p;constructor
 · intro he;subst p;exact consumedWidth3439 A P mx K U (A.succ j) r _ hn hp
 · intro _;simp [CountV,nOneNe A P]

include P in
theorem countNextOut(ρ:A.Env)(q b n T i e W F mx K U r out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hr:ltP A r mx)
 (hf:CountFrame A P q b n T i (num M 15) (A.succ n) (A.succ r) (A.succ r) mx K U r r out W):
 CountFrame A P q b n T (sc M i) (num M 16) (A.succ n) (A.succ (A.succ r)) (A.succ (A.succ r)) mx K U (A.succ r) (A.succ r) out W:=by
 have hread:=unconsumedWidth3439 A P mx K U r r (A.succ r) (lt_self_succ A C _) ((succ_le_lt A C _ _).mpr hr)
 apply countGrowOut A P ρ q b n T i e W F mx K U r r (A.succ r) out 1 16 ctx ht hout (by decide) (by decide) (countTableOne A P) hread _ hf
 intro p
 have h:=countConsume3439 A P mx K U (A.succ r) r p
 simpa [CountV,nOneNe A P] using h

include P in
theorem countEndOut(ρ:A.Env)(q b n T i e W F mx K U out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)
 (hf:CountFrame A P q b n T i (num M 15) (A.succ n) (A.succ mx) (A.succ mx) mx K U mx mx out W):
 CountFrame A P q b n T (sc M i) q (A.succ n) (A.succ mx) (A.succ mx) mx K U mx mx out W:=by
 let h:=A.succ mx
 let H0:=CountH A h h
 let V:=CountV A P mx K U mx mx
 have hr:V (num M 1) h=num M 2:=countDelimiter3439 A P mx K U mx mx (le_refl A C _)
 have hw:V A.zero h=num M 0:=by simp [V,CountV,h,widthCellBlank A P];rfl
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out 15 0 2 68 0 2 1 1 H0 H0 V V
   ctx ht (by decide) (by decide) (by decide) (countTableEnd A P)
   (by simpa [H0,CountH] using hw) (by simpa [H0,CountH,nOneNe A P] using hr)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;constructor
       · intro he;subst p;simpa [H0,CountH] using hw
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [H0,CountH,nOneNe A P] using hr
       · intro _;rfl)
   hout hf
 unfold staticDestV at hh;rw [(countTableEnd A P).1,if_neg (by decide :¬68<68),if_pos rfl] at hh
 exact hh

#print axioms countGrowOut
#print axioms countZeroOut
#print axioms countNextOut
#print axioms countEndOut
end ATG.PAResearch.A3457
