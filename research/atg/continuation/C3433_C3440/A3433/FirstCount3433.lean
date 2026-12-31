import RoundStep3433
namespace ATG.PAResearch.A3433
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







-- Concrete consumed first slot, scratch has its first unary stroke.
noncomputable def firstCountV(mx n F j p:A.α):A.α:=
 if p=num M 1 then (if j=A.zero then num M 1 else A.zero) else RoundV A P mx n F j p
noncomputable def firstCountH(j:A.α):A.α:=num M 2
def FirstCountFrame(q b n T i s W mx F:A.α):Prop:=
 StillFrame A P q b n T i s W (firstCountH A P) (firstCountV A P mx n F)
include P in
theorem numOneSucc:num M 1=A.succ A.zero:=by rw [numSucc2973 A P 0];rfl
include P in
theorem numTwoSucc:num M 2=A.succ (num M 1):=numSucc2973 A P 1
include P in
theorem firstCountPositive(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hmx:leP A (num M 1) mx)
 (hf:RoundFrame A P q b n T i (num M 15) (A.succ n) (num M 1) mx n F W):
 FirstCountFrame A P q b n T (sc M i) (num M 16) W mx F:=by
 have hread:QV A P mx n (oneA A) F (num M 1) (num M 1)=num M 1:=
  (metaRead A P mx n F _ hmx).trans (widthCellOne A P _ _ (by rw [numOneSucc A P];exact succ_pos A C _) hmx)
 have hh:=stillPhysical A P ρ q b n T i e W F 15 0 1 16 1 0 2 2
   (RoundH A P (num M 1)) (firstCountH A P) (RoundV A P mx n F) (firstCountV A P mx n F)
   ctx ht (by decide) (by decide) (by decide) countFirstTable
   (by simp [RoundH,RoundV,nOneNe A P,show num M 0=A.zero by rfl])
   (by simpa [RoundH,RoundV,nOneNe A P] using hread)
   (by simp [RoundH,firstCountH];exact Or.inr (Or.inr ⟨rfl,by rw [numTwoSucc A P,scEq3005 A P]⟩))
   (by simp [RoundH,firstCountH,nOneNe A P];exact Or.inr (Or.inr ⟨rfl,by rw [numTwoSucc A P,scEq3005 A P]⟩))
   (by intro p hp;simp only [RoundH,if_pos rfl];by_cases he:p=num M 1 <;> simp [firstCountV,he])
   (by intro p hp;simp only [RoundH,if_neg (nOneNe A P)];by_cases he:p=num M 1 <;> simp [firstCountV,he,nOneNe A P,show num M 0=A.zero by rfl])
   hf
 unfold staticDestV at hh
 rw [countFirstTable.1,if_pos (by decide :16<68)] at hh
 exact hh
include P in
theorem firstCountEmpty(ρ:A.Env)(q b n T i e W F:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hf:RoundFrame A P q b n T i (num M 15) (A.succ n) (num M 1) A.zero n F W):
 RoundFrame A P q b n T (sc M i) q (A.succ n) (num M 1) A.zero n F W:=by
 have hr:QV A P A.zero n (oneA A) F (num M 1) (num M 1)=num M 2:=by
   nth_rewrite 2 [numOneSucc A P];exact queryLeftMarker3431 A P A.zero n F (oneA A)
 have hh:=stillPhysical A P ρ q b n T i e W F 15 0 2 68 0 2 1 1
   (RoundH A P (num M 1)) (RoundH A P (num M 1)) (RoundV A P A.zero n F) (RoundV A P A.zero n F)
   ctx ht (by decide) (by decide) (by decide) countEndTable
   (by simp [RoundH,RoundV,nOneNe A P,show num M 0=A.zero by rfl])
   (by simpa [RoundH,RoundV,nOneNe A P] using hr)
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by intro p hp;constructor
       · intro he;subst p;simp [RoundH,RoundV,nOneNe A P,show num M 0=A.zero by rfl]
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [RoundH,RoundV,nOneNe A P] using hr
       · intro _;rfl)
   hf
 unfold staticDestV at hh
 rw [countEndTable.1,if_neg (by decide :¬68<68),if_pos rfl] at hh
 exact hh
#print axioms numOneSucc
#print axioms numTwoSucc
#print axioms firstCountPositive
#print axioms firstCountEmpty
end ATG.PAResearch.A3433
