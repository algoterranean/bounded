import StaticOut3463
import SealWipe3449
import ClearCells3455
namespace ATG.PAResearch.ROOT3463
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3369 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.A3433 ATG.PAResearch.A3449
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem sealOut3463(ρ:A.Env)(q b n T i e W F mx k U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hr:leP A r mx)(ho:leP A out T)
 (hf:AppendFrame A P q b n T i (num M 20) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx k) (A.succ a)) mx k U c r (A.succ a) B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M 21) (A.succ n) c (A.add (appendBase3447 A mx k) a) mx k U c r (A.succ a) B (oneA A) out W:=by
 let h:=A.add (appendBase3447 A mx k) (A.succ a)
 let h':=A.add (appendBase3447 A mx k) a
 have hb:widthCell A P c (A.succ c)=A.zero:=widthCellBlank A P c
 have hv:AppendV A P mx k U c r (A.succ a) B A.zero (num M 1) h=num M 0:=
   appendLaterEnd3447 A P mx k U c r (A.succ a) B hr (succ_pos A C a)
 have hm:h=sc M h':=by unfold h h';rw [(C).addS,scEq3005 A P]
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out 20 0 0 21 0 2 0 0
   (CountH A (A.succ c) h) (CountH A c h')
   (AppendV A P mx k U c r (A.succ a) B A.zero)
   (AppendV A P mx k U c r (A.succ a) B (oneA A))
   ctx ht (by decide) (by decide) (by decide) A3449.sealTable
   (by simp [CountH,AppendV,hb,show num M 0=A.zero by rfl])
   (by simpa [CountH,nOneNe A P] using hv)
   (by simp [CountH];exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩)
   (by simp [CountH,nOneNe A P];exact Or.inl ⟨rfl,Or.inr hm⟩)
   (by intro p hp;constructor
       · intro he;subst p;simp [CountH,AppendV,hb,show num M 0=A.zero by rfl]
       · intro _;simp [AppendV])
   (by intro p hp;simpa [CountH,nOneNe A P,h] using appendSeal3447 A P mx k U c r (A.succ a) B (num M 1) p (nOneNe A P))
   ho hf
 unfold staticDestV at hh;rw [A3449.sealTable.1,if_pos (by decide :21<68)] at hh
 exact hh

include P in
theorem wipeStepOut3463(ρ:A.Env)(q b n T i e W F mx k U c r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(ho:leP A out T)(hbit:(M).bit a B)
 (hf:AppendFrame A P q b n T i (num M 21) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx k) a) mx k U (A.succ c) r (A.succ a) B (oneA A) out W):
 AppendFrame A P q b n T (sc M i) (num M 21) (A.succ n) c (A.add (appendBase3447 A mx k) a) mx k U c r (A.succ a) B (oneA A) out W:=by
 let h:=A.add (appendBase3447 A mx k) a
 have hr:∀z,AppendV A P mx k U z r (A.succ a) B (oneA A) (num M 1) h=num M 1:=by
   intro z;simpa [h,hbit] using appendPayload3447 A P mx k U z r (A.succ a) B (oneA A) a (lt_self_succ A C a)
 have hw:widthCell A P (A.succ c) (A.succ c)=num M 1:= (scratchGrow3439 A P c (A.succ c)).1 rfl
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out 21 1 1 21 0 1 0 1
   (CountH A (A.succ c) h) (CountH A c h)
   (AppendV A P mx k U (A.succ c) r (A.succ a) B (oneA A))
   (AppendV A P mx k U c r (A.succ a) B (oneA A))
   ctx ht (by decide) (by decide) (by decide) (wipeTable 1 1 (by decide) (by decide))
   (by simpa [CountH,AppendV] using hw)
   (by simpa [CountH,nOneNe A P] using hr (A.succ c))
   (by simp [CountH];exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩)
   (by simp [CountH,nOneNe A P];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;simpa [CountH,show num M 0=A.zero by rfl] using wipeScratch3455 A P mx k U c r (A.succ a) B (oneA A) p)
   (by intro p hp;constructor
       · intro he;subst p;simpa [CountH,nOneNe A P] using hr c
       · intro _;exact appendScratchIndependent3455 A P _ _ _ _ _ _ _ _ _ _ _ (nOneNe A P))
   ho hf
 unfold staticDestV at hh;rw [(wipeTable 1 1 (by decide) (by decide)).1,if_neg (by decide :¬1=2),if_pos (by decide :21<68)] at hh
 exact hh

include P in
theorem wipeOriginOut3463(ρ:A.Env)(q b n T i e W F mx k U r a B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(ho:leP A out T)(hbit:(M).bit a B)
 (hf:AppendFrame A P q b n T i (num M 21) (A.succ n) A.zero (A.add (appendBase3447 A mx k) a) mx k U A.zero r (A.succ a) B (oneA A) out W):
 ClearFrame A P q b n T (sc M i) (num M 22) (A.succ n) (A.add (appendBase3447 A mx k) a) mx k U r (A.succ a) B out W:=by
 let h:=A.add (appendBase3447 A mx k) a
 have hr:AppendV A P mx k U A.zero r (A.succ a) B (oneA A) (num M 1) h=num M 1:=by
   simpa [h,hbit] using appendPayload3447 A P mx k U A.zero r (A.succ a) B (oneA A) a (lt_self_succ A C a)
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out 21 2 1 22 0 1 1 1
   (CountH A A.zero h) (CountH A A.zero h)
   (AppendV A P mx k U A.zero r (A.succ a) B (oneA A))
   (ClearV A P mx k U r (A.succ a) B)
   ctx ht (by decide) (by decide) (by decide) (wipeTable 2 1 (by decide) (by decide))
   (by simp [CountH,AppendV,widthCell])
   (by simpa [CountH,nOneNe A P] using hr)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;simpa [CountH,show num M 0=A.zero by rfl] using clearOrigin3455 A P mx k U r (A.succ a) B p)
   (by intro p hp;constructor
       · intro he;subst p;simpa [ClearV,CountH,nOneNe A P] using hr
       · intro _;simp [ClearV,nOneNe A P])
   ho hf
 unfold staticDestV at hh;rw [(wipeTable 2 1 (by decide) (by decide)).1,if_pos rfl,if_pos (by decide :22<68)] at hh
 exact hh
#print axioms sealOut3463
#print axioms wipeStepOut3463
#print axioms wipeOriginOut3463
end ATG.PAResearch.ROOT3463
