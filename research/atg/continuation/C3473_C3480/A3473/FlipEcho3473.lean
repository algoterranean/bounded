import ActualCallOut3471
import UnitPattern3459

namespace ATG.PAResearch.A3473
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.A3369
open ATG.PAResearch.A3425 ATG.PAResearch.A3433 ATG.PAResearch.A3457 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
open ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463 ATG.PAResearch.ROOT3471 ATG.PAResearch.Z3459
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual silent statically selected wrapper row, no change to either
-- work tape or the original input/output prefix length.
include P in
theorem clearEcho3473(ρ:A.Env)(q b n T i e W F mx K U r a B out h h':A.α)(s v d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hs:s<67)(hv:v<3)(hd:d<68)
 (tab:StillTable s 0 v d 0 v 1 mv)
 (hread:ClearV A P mx K U r a B (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:ClearFrame A P q b n T i (num M s) (A.succ n) h mx K U r a B out W):
 ClearFrame A P q b n T (A.succ i) (num M d) (A.succ n) h' mx K U r a B out W:=by
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out s 0 v d 0 v 1 mv
   (CountH A A.zero h) (CountH A A.zero h') (ClearV A P mx K U r a B) (ClearV A P mx K U r a B)
   ctx ht hs (by decide) hv tab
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
   hout hf
 unfold staticDestV at hh;rw [tab.1,if_pos hd,scEq3005 A P] at hh
 exact hh

include P in
theorem clearLeft3473(ρ:A.Env)(q b n T i e W F mx K U r a B out h:A.α)(s v d:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hs:s<67)(hv:v<3)(hd:d<68)
 (tab:StillTable s 0 v d 0 v 1 0)
 (hread:ClearV A P mx K U r a B (num M 1) (A.succ h)=num M v)
 (hf:ClearFrame A P q b n T i (num M s) (A.succ n) (A.succ h) mx K U r a B out W):
 ClearFrame A P q b n T (A.succ i) (num M d) (A.succ n) h mx K U r a B out W:=
 clearEcho3473 A P ρ q b n T i e W F mx K U r a B out _ _ s v d 0 ctx ht hout hs hv hd tab hread
  (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf

include P in
theorem clearRight3473(ρ:A.Env)(q b n T i e W F mx K U r a B out h:A.α)(s v d:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hs:s<67)(hv:v<3)(hd:d<68)
 (tab:StillTable s 0 v d 0 v 1 2)
 (hread:ClearV A P mx K U r a B (num M 1) h=num M v)
 (hf:ClearFrame A P q b n T i (num M s) (A.succ n) h mx K U r a B out W):
 ClearFrame A P q b n T (A.succ i) (num M d) (A.succ n) (A.succ h) mx K U r a B out W:=
 clearEcho3473 A P ρ q b n T i e W F mx K U r a B out _ _ s v d 2 ctx ht hout hs hv hd tab hread
  (Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)) hf

theorem flipStartTable3473 : StillTable 24 0 2 25 0 2 1 2 := by unfold StillTable; decide
theorem flipEndZero3473 : StillTable 25 0 0 25 0 0 1 2 := by unfold StillTable; decide
theorem flipEndOne3473 : StillTable 25 0 1 25 0 1 1 2 := by unfold StillTable; decide
theorem flipEndMarker3473 : StillTable 25 0 2 43 0 2 1 0 := by unfold StillTable; decide

include P in
theorem flipStartStep3473(ρ:A.Env)(q b n T i e W F mx K U r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hr:leP A r mx)
 (hf:ClearFrame A P q b n T i (num M 24) (A.succ n) (A.succ mx) mx K U r a B out W):
 ClearFrame A P q b n T (A.succ i) (num M 25) (A.succ n) (queryBase3431 A mx) mx K U r a B out W:=
 clearRight3473 A P ρ q b n T i e W F mx K U r a B out _ 24 2 25 ctx ht hout
   (by decide) (by decide) (by decide) flipStartTable3473 (clearQueryMarker3455 A P mx K U r a B hr) hf

include P in
theorem flipEndStep3473(ρ:A.Env)(q b n T i e W F mx K U r a B out h:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)
 (hr:ClearV A P mx K U r a B (num M 1) h=A.zero∨ClearV A P mx K U r a B (num M 1) h=num M 1)
 (hf:ClearFrame A P q b n T i (num M 25) (A.succ n) h mx K U r a B out W):
 ClearFrame A P q b n T (A.succ i) (num M 25) (A.succ n) (A.succ h) mx K U r a B out W:=by
 rcases hr with h0|h1
 · exact clearRight3473 A P ρ q b n T i e W F mx K U r a B out h 25 0 25 ctx ht hout (by decide) (by decide) (by decide) flipEndZero3473 h0 hf
 · exact clearRight3473 A P ρ q b n T i e W F mx K U r a B out h 25 1 25 ctx ht hout (by decide) (by decide) (by decide) flipEndOne3473 h1 hf

#print axioms clearEcho3473
#print axioms clearLeft3473
#print axioms clearRight3473
#print axioms flipStartStep3473
#print axioms flipEndStep3473
end ATG.PAResearch.A3473
