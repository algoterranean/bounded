import SelectedRow3603
import SourceMotion3627
namespace ATG.PAResearch.Z3627
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.Z3595 ATG.PAResearch.Z3603
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 1600000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def actHeads3627(H:A.α→A.α)(base S new0 new1 newO:A.α)(j:Nat):A.α→A.α:=fun lane=>
 if lane=num M 3 then pairPos3587 A base (num M j)
 else if lane=num M 4 then S
 else if lane=num M 0∧4≤j then new0
 else if lane=num M 1∧5≤j then new1
 else if lane=num M 2∧6≤j then newO
 else H lane
def inputSchedule3627(ip ip':A.α)(j:Nat):A.α:=if j<3 then ip else ip'
def scanSchedule3627(a a':Nat)(j:Nat):Nat:=if j<3 then a else a'

include P in
theorem actHeadsStart3627(H:A.α→A.α)(base S new0 new1 newO:A.α):
 actHeads3627 A P H base S new0 new1 newO 0=destHeads3595 A P H base S:=by
 funext lane
 simp [actHeads3627,destHeads3595,pairPosZero3587 A P,show num M 0=A.zero from rfl]

include P in
theorem actHeadsCode3627(H:A.α→A.α)(base S new0 new1 newO:A.α)(j:Nat):
 actHeads3627 A P H base S new0 new1 newO j (num M 3)=pairPos3587 A base (num M j):=by simp [actHeads3627]

include P in
theorem inputScheduleMoves3627(ip ip' n:A.α)(val:Nat→Nat)
 (hm:inputMoveI M ip ip' (num M (val 2)) (sc M n)):
 ∀j,j<6→inputMoveI M (inputSchedule3627 A ip ip' j) (inputSchedule3627 A ip ip' (j+1)) (num M (actIM3595 j (val j))) (sc M n):=by
 intro j hj
 have he:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
 have hstay(x:A.α):inputMoveI M x x (num M 1) (sc M n):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [inputSchedule3627,actIM3595] <;> first |exact hm|exact hstay ip|exact hstay ip'

include P in
theorem inputScheduleScans3627(ip ip' n F:A.α)(a a':Nat)
 (ha:a≤3)(ha':a'≤3)(hip:leP A ip (sc M n))(hip':leP A ip' (sc M n))
 (hA:inputSymbolI M n ip (num M a) F)(hA':inputSymbolI M n ip' (num M a') F):
 ∀j,j<6→scanSchedule3627 a a' j≤3∧
 inputSymbolI M n (inputSchedule3627 A ip ip' j) (num M (scanSchedule3627 a a' j)) F∧
 leP A (inputSchedule3627 A ip ip' j) (sc M n):=by
 intro j hj;by_cases h:j<3 <;> simp [scanSchedule3627,inputSchedule3627,h,ha,ha',hip,hip',hA,hA']

include P in
theorem actHeadsMoves3627(H:A.α→A.α)(base S new0 new1 newO:A.α)(val:Nat→Nat)
 (h0:moveI M (H (num M 0)) new0 (num M (val 3)))
 (h1:moveI M (H (num M 1)) new1 (num M (val 4)))
 (hO:moveI M (H (num M 2)) newO (num M (if 0<val 5 then 2 else 1))):
 ∀j,j<6→∀k,k<5→moveI M
   (atHead3555 A P (actHeads3627 A P H base S new0 new1 newO j) 3 (A.succ (pairPos3587 A base (num M j))) (num M k))
   (actHeads3627 A P H base S new0 new1 newO (j+1) (num M k)) (num M (actMv3595 j (val j) k)):=by
 intro j hj k hk
 have hStay(x:A.α):moveI M x x (num M 1):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hRight(x:A.α):moveI M x (A.succ x) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hj':j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
 have hk':k=0∨k=1∨k=2∨k=3∨k=4:=by omega
 rcases hk' with rfl|rfl|rfl|rfl|rfl
 · rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [atHead3555,actHeads3627,actMv3595,numEq3370 A P] <;> first |exact h0|exact hStay _ 
 · rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [atHead3555,actHeads3627,actMv3595,numEq3370 A P] <;> first |exact h1|exact hStay _
 · rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [atHead3555,actHeads3627,actMv3595,numEq3370 A P] <;> first |exact hO|exact hStay _
 · simp only [atHead3555,actHeads3627,actMv3595,if_pos rfl]
   rw [pairPosNumSucc3587 A P];exact hRight _
 · rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [atHead3555,actHeads3627,actMv3595,numEq3370 A P] <;> exact hStay _

#print axioms actHeadsStart3627
#print axioms actHeadsCode3627
#print axioms inputScheduleMoves3627
#print axioms inputScheduleScans3627
#print axioms actHeadsMoves3627
end ATG.PAResearch.Z3627
