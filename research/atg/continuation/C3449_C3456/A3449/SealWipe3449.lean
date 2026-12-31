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













theorem sealTable:StillTable 20 0 0 21 0 2 0 0:=by unfold StillTable;decide
theorem wipeTable(w v:Nat)(hw:w<3)(hv:v<3):StillTable 21 w v (if w=2 then 22 else 21) 0 v (if w=2 then 1 else 0) 1:=by
 interval_cases w <;> interval_cases v <;> unfold StillTable <;> decide

include P in
theorem firstSeal(ρ:A.Env)(q b n T i e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)
 (hf:AppendFrame A P q b n T i (num M 20) (A.succ n) (num M 2) (A.add (appendBase3447 A mx n) (num M 15)) mx n F (num M 1) (num M 1) (num M 15) B A.zero A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 21) (A.succ n) (num M 1) (A.add (appendBase3447 A mx n) (num M 14)) mx n F (num M 1) (num M 1) (num M 15) B (oneA A) A.zero W:=by
 let h:=A.add (appendBase3447 A mx n) (num M 15)
 let h':=A.add (appendBase3447 A mx n) (num M 14)
 have hb:widthCell A P (num M 1) (num M 2)=A.zero:=by rw [numTwoSucc A P];exact widthCellBlank A P _
 have hv:AppendV A P mx n F (num M 1) (num M 1) (num M 15) B A.zero (num M 1) h=num M 0:=
  appendLaterEnd3447 A P mx n F (num M 1) (num M 1) (num M 15) B hmx (numeralLt A P 0 15 (by decide))
 have hm:h=sc M h':=by unfold h h';rw [numSucc2973 A P 14,(C).addS,scEq3005 A P]
 have hh:=stillPhysical A P ρ q b n T i e W F 20 0 0 21 0 2 0 0
   (CountH A (num M 2) h) (CountH A (num M 1) h')
   (AppendV A P mx n F (num M 1) (num M 1) (num M 15) B A.zero)
   (AppendV A P mx n F (num M 1) (num M 1) (num M 15) B (oneA A))
   ctx ht (by decide) (by decide) (by decide) sealTable
   (by simp [CountH,AppendV,hb,show num M 0=A.zero by rfl])
   (by simpa [CountH,nOneNe A P] using hv)
   (by simp [CountH];exact Or.inl ⟨rfl,Or.inr (by rw [numTwoSucc A P,scEq3005 A P])⟩)
   (by simp [CountH,nOneNe A P];exact Or.inl ⟨rfl,Or.inr hm⟩)
   (by intro p hp;constructor
       · intro he;subst p;simp [CountH,AppendV,hb,show num M 0=A.zero by rfl]
       · intro _;simp [AppendV])
   (by intro p hp;simpa [CountH,nOneNe A P,h] using appendSeal3447 A P mx n F (num M 1) (num M 1) (num M 15) B (num M 1) p (nOneNe A P))
   hf
 unfold staticDestV at hh;rw [sealTable.1,if_pos (by decide :21<68)] at hh
 exact hh

include P in
theorem wipeWidthOne(p:A.α):
 (p=num M 1→widthCell A P A.zero p=A.zero)∧(p≠num M 1→widthCell A P A.zero p=widthCell A P (num M 1) p):=by
 -- direct zero-width cells; the only differing slot is the actual first unary bit
 constructor
 · intro hp;subst p;rw [numOneSucc A P];exact widthCellBlank A P _
 · intro hp
   by_cases hz:p=A.zero
   · simp [hz,widthCell]
   · have hn:¬leP A p A.zero:=by intro he;exact hz (le_antisymm A C _ _ he (zero_le A C _))
     have hn1:¬leP A p (num M 1):=by
       intro he;obtain ⟨j,hj,hjp⟩:=finiteIndex2973 A P p 1 he
       interval_cases j
       · exact hz hjp
       · exact hp hjp
     simp [widthCell,hz,hn,hn1]

include P in
theorem firstWipe(ρ:A.Env)(q b n T i e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hbit:(M).bit (num M 14) B)
 (hf:AppendFrame A P q b n T i (num M 21) (A.succ n) (num M 1) (A.add (appendBase3447 A mx n) (num M 14)) mx n F (num M 1) (num M 1) (num M 15) B (oneA A) A.zero W):
 AppendFrame A P q b n T (sc M i) (num M 21) (A.succ n) A.zero (A.add (appendBase3447 A mx n) (num M 14)) mx n F A.zero (num M 1) (num M 15) B (oneA A) A.zero W:=by
 let h:=A.add (appendBase3447 A mx n) (num M 14)
 have hr:∀c,AppendV A P mx n F c (num M 1) (num M 15) B (oneA A) (num M 1) h=num M 1:=by
   intro c;simpa [h,hbit] using appendPayload3447 A P mx n F c (num M 1) (num M 15) B (oneA A) (num M 14) (numeralLt A P 14 15 (by decide))
 have hh:=stillPhysical A P ρ q b n T i e W F 21 1 1 21 0 1 0 1
   (CountH A (num M 1) h) (CountH A A.zero h)
   (AppendV A P mx n F (num M 1) (num M 1) (num M 15) B (oneA A))
   (AppendV A P mx n F A.zero (num M 1) (num M 15) B (oneA A))
   ctx ht (by decide) (by decide) (by decide) (wipeTable 1 1 (by decide) (by decide))
   (by simp [CountH,AppendV,widthCell,nOneNe A P,le_refl A C _])
   (by simpa [CountH,nOneNe A P] using hr (num M 1))
   (by simp [CountH];exact Or.inl ⟨rfl,Or.inr (by rw [numOneSucc A P,scEq3005 A P])⟩)
   (by simp [CountH,nOneNe A P];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;simpa [CountH,AppendV,show num M 0=A.zero by rfl] using wipeWidthOne A P p)
   (by intro p hp;constructor
       · intro he;subst p;simpa [CountH,nOneNe A P] using hr A.zero
       · intro _;simp [AppendV,CountV,nOneNe A P])
   hf
 unfold staticDestV at hh;rw [(wipeTable 1 1 (by decide) (by decide)).1,if_neg (by decide :¬1=2),if_pos (by decide :21<68)] at hh
 exact hh

include P in
theorem wipeOrigin(ρ:A.Env)(q b n T i e W F mx B:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hbit:(M).bit (num M 14) B)
 (hf:AppendFrame A P q b n T i (num M 21) (A.succ n) A.zero (A.add (appendBase3447 A mx n) (num M 14)) mx n F A.zero (num M 1) (num M 15) B (oneA A) A.zero W):
 ClearFrame A P q b n T (sc M i) (num M 22) (A.succ n) (A.add (appendBase3447 A mx n) (num M 14)) mx n F (num M 1) (num M 15) B A.zero W:=by
 let h:=A.add (appendBase3447 A mx n) (num M 14)
 have hr:AppendV A P mx n F A.zero (num M 1) (num M 15) B (oneA A) (num M 1) h=num M 1:=by
   simpa [h,hbit] using appendPayload3447 A P mx n F A.zero (num M 1) (num M 15) B (oneA A) (num M 14) (numeralLt A P 14 15 (by decide))
 have hh:=stillPhysical A P ρ q b n T i e W F 21 2 1 22 0 1 1 1
   (CountH A A.zero h) (CountH A A.zero h)
   (AppendV A P mx n F A.zero (num M 1) (num M 15) B (oneA A))
   (ClearV A P mx n F (num M 1) (num M 15) B)
   ctx ht (by decide) (by decide) (by decide) (wipeTable 2 1 (by decide) (by decide))
   (by simp [CountH,AppendV,widthCell])
   (by simpa [CountH,nOneNe A P] using hr)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;constructor
       · intro _;simp [ClearV,show num M 0=A.zero by rfl]
       · intro he;have hz:p≠A.zero:=by simpa [CountH] using he
         have hn:¬leP A p A.zero:=by intro hl;exact hz (le_antisymm A C _ _ hl (zero_le A C _))
         simp [ClearV,AppendV,widthCell,hz,hn])
   (by intro p hp;constructor
       · intro he;subst p;simpa [ClearV,CountH,nOneNe A P] using hr
       · intro _;simp [ClearV,nOneNe A P])
   hf
 unfold staticDestV at hh;rw [(wipeTable 2 1 (by decide) (by decide)).1,if_pos rfl,if_pos (by decide :22<68)] at hh
 exact hh

#print axioms sealTable
#print axioms wipeTable
#print axioms firstSeal
#print axioms wipeWidthOne
#print axioms firstWipe
#print axioms wipeOrigin
end ATG.PAResearch.A3449
