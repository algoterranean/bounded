import Scratch3441
import StaticOut3463
namespace ATG.PAResearch.A3457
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
theorem scratchEchoOut(ρ:A.Env)(q b n T i e W F mx K U c a B h0 h0' out:A.α)(s w d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A c mx)(hout:leP A out T)(ha:ltP A A.zero a)
 (hs:s<67)(hw:w<3)(hd:d<68)(tab:StillTable s w 0 d w 0 mv 1)
 (hread:widthCell A P c h0=num M w)
 (hm:moveI M h0 h0' (num M mv))
 (hf:AppendFrame A P q b n T i (num M s) (A.succ n) h0 (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M d) (A.succ n) h0' (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W:=by
 let h:=A.add (appendBase3447 A mx K) a
 let V:=AppendV A P mx K U c c a B A.zero
 have hv:V (num M 1) h=num M 0:=appendLaterEnd3447 A P mx K U c c a B hmx ha
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out s w 0 d w 0 mv 1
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
   hout hf
 unfold staticDestV at hh;rw [tab.1,if_pos hd] at hh
 exact hh


#print axioms scratchEchoOut
end ATG.PAResearch.A3457
