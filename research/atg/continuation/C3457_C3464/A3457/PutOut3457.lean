import Put3441
import StaticOut3463
import AppendEnd3447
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










-- The literal native PUT states write one actual raw bit and advance the
-- work1 head, preserving scratch, original payload and untouched cells.
include P in
theorem putPhysicalOut(ρ:A.Env)(q b n T i e W F mx k U c r a B h0 out:A.α)(s w v:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)
 (hs:28≤s)(hs':s≤42)(hw:w<3)(hv:v<3)
 (hwread:widthCell A P c h0=num M w)
 (hvread:AppendV A P mx k U c r a B A.zero (num M 1) (A.add (appendBase3447 A mx k) a)=num M v)
 (hbit:(if (M).bit a B then num M 1 else A.zero)=num M (putBit s))
 (hf:AppendFrame A P q b n T i (num M s) (A.succ n) h0 (A.add (appendBase3447 A mx k) a) mx k U c r a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M (putDest s)) (A.succ n) h0 (A.add (appendBase3447 A mx k) (A.succ a)) mx k U c r (A.succ a) B A.zero out W:=by
 let h:=A.add (appendBase3447 A mx k) a
 let h':=A.add (appendBase3447 A mx k) (A.succ a)
 have hm:moveI M h h' (num M 2):=Or.inr (Or.inr ⟨rfl,by unfold h h';rw [(C).addS,scEq3005 A P]⟩)
 have hh:=stillPhysicalOut A P ρ q b n T i e W F out s w v (putDest s) w (putBit s) 1 2
    (CountH A h0 h) (CountH A h0 h') (AppendV A P mx k U c r a B A.zero) (AppendV A P mx k U c r (A.succ a) B A.zero)
    ctx ht (by omega) hw hv (putTable s w v hs hs' hw hv)
    (by simpa [CountH,AppendV] using hwread)
    (by simpa [CountH,nOneNe A P] using hvread)
    (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
    (by simpa [CountH,nOneNe A P] using hm)
    (by intro p hp;constructor
        · intro he;subst p;simpa [CountH,AppendV] using hwread
        · intro _;simp [AppendV])
    (by intro p hp;have hnew:=appendWrite3447 A P mx k U c r a B (num M 1) p (nOneNe A P)
        simp only [CountH,if_neg (nOneNe A P)]
        exact ⟨fun he=>(hnew.1 he).trans hbit,hnew.2⟩)
    hout hf
 unfold staticDestV at hh
 rw [(putTable s w v hs hs' hw hv).1,if_pos (by unfold putDest;split_ifs <;> omega :putDest s<68)] at hh
 exact hh



include P in
theorem putBlankOut(ρ:A.Env)(q b n T i e W F mx K U c a B out:A.α)(s:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hc:leP A c mx)
 (hs:28≤s)(hs':s≤42)(hb:(if (M).bit a B then num M 1 else A.zero)=num M (putBit s))
 (hf:AppendFrame A P q b n T i (num M s) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M (putDest s)) (A.succ n) (A.succ c) (A.add (appendBase3447 A mx K) (A.succ a)) mx K U c c (A.succ a) B A.zero out W:=by
 have hh:=appendEndRead3447 A P mx K U c c a B hc
 by_cases hz:a=A.zero
 · exact putPhysicalOut A P ρ q b n T i e W F mx K U c c a B (A.succ c) out s 0 2 ctx ht hout hs hs' (by decide) (by decide) (widthCellBlank A P _) (by simpa [hz] using hh) hb hf
 · exact putPhysicalOut A P ρ q b n T i e W F mx K U c c a B (A.succ c) out s 0 0 ctx ht hout hs hs' (by decide) (by decide) (widthCellBlank A P _) (by simpa [hz] using hh) hb hf


include P in
theorem putAnyOut(ρ:A.Env)(q b n T i e W F mx K U c a B h0 out:A.α)(s:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hout:leP A out T)(hc:leP A c mx)
 (hs:28≤s)(hs':s≤42)(hb:(if (M).bit a B then num M 1 else A.zero)=num M (putBit s))
 (hf:AppendFrame A P q b n T i (num M s) (A.succ n) h0 (A.add (appendBase3447 A mx K) a) mx K U c c a B A.zero out W):
 AppendFrame A P q b n T (sc M i) (num M (putDest s)) (A.succ n) h0 (A.add (appendBase3447 A mx K) (A.succ a)) mx K U c c (A.succ a) B A.zero out W:=by
 obtain ⟨w,hw,hwr⟩:∃w:Nat,w<3∧widthCell A P c h0=num M w:=by
   unfold widthCell
   split_ifs
   · exact ⟨2,by decide,rfl⟩
   · exact ⟨1,by decide,rfl⟩
   · exact ⟨0,by decide,rfl⟩
 have hh:=appendEndRead3447 A P mx K U c c a B hc
 obtain ⟨v,hv,hvr⟩:∃v:Nat,v<3∧AppendV A P mx K U c c a B A.zero (num M 1) (A.add (appendBase3447 A mx K) a)=num M v:=by
   by_cases hz:a=A.zero
   · exact ⟨2,by decide,by simpa [hz] using hh⟩
   · exact ⟨0,by decide,by simpa [hz] using hh⟩
 exact putPhysicalOut A P ρ q b n T i e W F mx K U c c a B h0 out s w v ctx ht hout hs hs' hw hv hwr hvr hb hf

#print axioms putPhysicalOut
#print axioms putBlankOut
#print axioms putAnyOut
end ATG.PAResearch.A3457
