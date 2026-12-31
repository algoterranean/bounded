import FirstCount3433
import CountBridge3439
import AppendCells3447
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










def putDest(s:Nat):Nat:=if s=33 then 18 else if s=36 then 19 else if s=42 then 20 else s+1
def putBit(s:Nat):Nat:=if s∈[32,33,34,37,39,42] then 1 else 0

theorem putTable(s w v:Nat)(hs:28≤s)(hs':s≤42)(hw:w<3)(hv:v<3):
 StillTable s w v (putDest s) w (putBit s) 1 2:=by
 interval_cases s <;> interval_cases w <;> interval_cases v <;> unfold StillTable putDest putBit <;> decide

include P in
theorem countToAppend(q b n T i s h0 h1 mx k F c r B W:A.α)
 (hf:CountFrame A P q b n T i s (A.succ n) h0 h1 mx k F c r A.zero W):
 AppendFrame A P q b n T i s (A.succ n) h0 h1 mx k F c r A.zero B A.zero A.zero W:=by
 have hv:AppendV A P mx k F c r A.zero B A.zero=CountV A P mx k F c r:=by funext j p;exact appendZero3447 A P mx k F c r B j p
 unfold AppendFrame;rw [hv];exact hf

-- The literal native PUT states write one actual raw bit and advance the
-- work1 head, preserving scratch, original payload and untouched cells.
include P in
theorem putPhysical(ρ:A.Env)(q b n T i e W F mx k c r a B h0:A.α)(s w v:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hs:28≤s)(hs':s≤42)(hw:w<3)(hv:v<3)
 (hwread:widthCell A P c h0=num M w)
 (hvread:AppendV A P mx k F c r a B A.zero (num M 1) (A.add (appendBase3447 A mx k) a)=num M v)
 (hbit:(if (M).bit a B then num M 1 else A.zero)=num M (putBit s))
 (hf:AppendFrame A P q b n T i (num M s) (A.succ n) h0 (A.add (appendBase3447 A mx k) a) mx k F c r a B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M (putDest s)) (A.succ n) h0 (A.add (appendBase3447 A mx k) (A.succ a)) mx k F c r (A.succ a) B A.zero A.zero W:=by
 let h:=A.add (appendBase3447 A mx k) a
 let h':=A.add (appendBase3447 A mx k) (A.succ a)
 have hm:moveI M h h' (num M 2):=Or.inr (Or.inr ⟨rfl,by unfold h h';rw [(C).addS,scEq3005 A P]⟩)
 have hh:=stillPhysical A P ρ q b n T i e W F s w v (putDest s) w (putBit s) 1 2
    (CountH A h0 h) (CountH A h0 h') (AppendV A P mx k F c r a B A.zero) (AppendV A P mx k F c r (A.succ a) B A.zero)
    ctx ht (by omega) hw hv (putTable s w v hs hs' hw hv)
    (by simpa [CountH,AppendV] using hwread)
    (by simpa [CountH,nOneNe A P] using hvread)
    (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
    (by simpa [CountH,nOneNe A P] using hm)
    (by intro p hp;constructor
        · intro he;subst p;simpa [CountH,AppendV] using hwread
        · intro _;simp [AppendV])
    (by intro p hp;have hnew:=appendWrite3447 A P mx k F c r a B (num M 1) p (nOneNe A P)
        simp only [CountH,if_neg (nOneNe A P)]
        exact ⟨fun he=>(hnew.1 he).trans hbit,hnew.2⟩)
    hf
 unfold staticDestV at hh
 rw [(putTable s w v hs hs' hw hv).1,if_pos (by unfold putDest;split_ifs <;> omega :putDest s<68)] at hh
 exact hh

#print axioms putTable
#print axioms countToAppend
#print axioms putPhysical
end ATG.PAResearch.A3441
