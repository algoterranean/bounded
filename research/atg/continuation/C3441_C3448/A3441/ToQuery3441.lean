import FirstCount3433
import CountDefs3439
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








include P in
theorem oneSlot(p:A.α):p≠A.zero∧leP A p (num M 1)↔p=num M 1:=by
 constructor
 · rintro ⟨hn,hl⟩;obtain ⟨i,hi,he⟩:=finiteIndex2973 A P p 1 hl
   interval_cases i
   · exact False.elim (hn he)
   · exact he
 · intro he;subst p;exact ⟨nOneNe A P,le_refl A C _⟩
include P in
theorem firstCountCells(mx n F:A.α):firstCountV A P mx n F=CountV A P mx n F (num M 1) (num M 1):=by
 funext j p
 by_cases hj:j=A.zero
 · subst j
   simp only [firstCountV,CountV,RoundV,widthCell,if_pos rfl]
   by_cases hp:p=num M 1
   · subst p;simp [nOneNe A P,le_refl A C _]
   · by_cases hz:p=A.zero
     · simp [hp,hz,Ne.symm (nOneNe A P)]
     · have hn:¬leP A p (num M 1):=by intro hh;exact hp ((oneSlot A P p).mp ⟨hz,hh⟩)
       simp [hp,hz,hn]
 · simp [firstCountV,CountV,RoundV,hj,oneSlot A P p]
include P in
theorem firstCountAsFrame(q b n T i W mx F:A.α)
 (hf:FirstCountFrame A P q b n T i (num M 16) W mx F):
 CountFrame A P q b n T i (num M 16) (A.succ n) (num M 2) (num M 2) mx n F (num M 1) (num M 1) A.zero W:=by
 unfold FirstCountFrame StillFrame at hf
 rw [firstCountCells A P] at hf
 have he:firstCountH A P=CountH A (num M 2) (num M 2):=by funext j;simp [firstCountH,CountH]
 rw [he] at hf
 exact hf

theorem toQueryTable(v:Nat)(hv:v<3):StillTable 16 0 v (if v=2 then 17 else 16) 0 v 1 2:=by
 interval_cases v <;> unfold StillTable <;> decide
include P in
theorem toQueryEcho(ρ:A.Env)(q b n T i e W F mx h:A.α)(v d:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hv:v<3)(hd:d<68)
 (tab:StillTable 16 0 v d 0 v 1 2)
 (hread:CountV A P mx n F (num M 1) (num M 1) (num M 1) h=num M v)
 (hf:CountFrame A P q b n T i (num M 16) (A.succ n) (num M 2) h mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (sc M i) (num M d) (A.succ n) (num M 2) (A.succ h) mx n F (num M 1) (num M 1) A.zero W:=by
 have hb:widthCell A P (num M 1) (num M 2)=A.zero:=by rw [numTwoSucc A P];exact widthCellBlank A P _
 have hh:=stillPhysical A P ρ q b n T i e W F 16 0 v d 0 v 1 2
   (CountH A (num M 2) h) (CountH A (num M 2) (A.succ h))
   (CountV A P mx n F (num M 1) (num M 1)) (CountV A P mx n F (num M 1) (num M 1))
   ctx ht (by decide) (by decide) hv tab (by simp [CountH,CountV,hb,show num M 0=A.zero by rfl])
   (by simpa [CountH,nOneNe A P] using hread)
   (by simp [CountH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by simp [CountH,nOneNe A P];exact Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩))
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
theorem toQueryData(ρ:A.Env)(q b n T i e W F mx h:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hgt:ltP A (num M 1) h)(hle:leP A h mx)
 (hf:CountFrame A P q b n T i (num M 16) (A.succ n) (num M 2) h mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (sc M i) (num M 16) (A.succ n) (num M 2) (A.succ h) mx n F (num M 1) (num M 1) A.zero W:=by
 have hn:¬leP A h (num M 1):=lt_not_le A C _ _ hgt
 have hz:ltP A A.zero h:=le_lt_trans A C _ _ _ (zero_le A C _) hgt
 have hread:CountV A P mx n F (num M 1) (num M 1) (num M 1) h=num M 1:=by
   simp [CountV,nOneNe A P,hn,metaRead A P mx n F h hle,widthCellOne A P h mx hz hle]
 exact toQueryEcho A P ρ q b n T i e W F mx h 1 16 ctx ht (by decide) (by decide) (toQueryTable 1 (by decide)) hread hf
include P in
theorem toQueryMarker(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hm:leP A (num M 1) mx)
 (hf:CountFrame A P q b n T i (num M 16) (A.succ n) (num M 2) (A.succ mx) mx n F (num M 1) (num M 1) A.zero W):
 CountFrame A P q b n T (sc M i) (num M 17) (A.succ n) (num M 2) (A.succ (A.succ mx)) mx n F (num M 1) (num M 1) A.zero W:=by
 have hn:¬leP A (A.succ mx) (num M 1):=lt_not_le A C _ _ (le_lt_trans A C _ _ _ hm (lt_self_succ A C _))
 have hr:CountV A P mx n F (num M 1) (num M 1) (num M 1) (A.succ mx)=num M 2:=by
   simp [CountV,nOneNe A P,hn,queryLeftMarker3431 A P]
 exact toQueryEcho A P ρ q b n T i e W F mx _ 2 17 ctx ht (by decide) (by decide) (toQueryTable 2 (by decide)) hr hf
#print axioms oneSlot
#print axioms firstCountCells
#print axioms firstCountAsFrame
#print axioms toQueryTable
#print axioms toQueryEcho
#print axioms toQueryData
#print axioms toQueryMarker
end ATG.PAResearch.A3441
