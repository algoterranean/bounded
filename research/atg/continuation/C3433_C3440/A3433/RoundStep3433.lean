import RoundBase3433
import RoundDefs3439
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






include P in
theorem metaRead(mx n F p:A.α)(hp:leP A p mx):
 QV A P mx n (oneA A) F (num M 1) p=widthCell A P mx p:=by
 have hlt:ltP A p (A.succ mx):=(lt_succ_le A C _ _).mpr hp
 have hn:p≠A.succ mx:=by intro he;rw [he] at hlt;exact lt_irrefl A C _ hlt
 have hmark:p≠A.add (queryBase3431 A mx) n:=by intro he;rw [he] at hlt;exact lt_irrefl A C _ (lt_trans A C _ _ _ hlt (queryBeyond A P mx n))
 have hhit:¬copyHit3431 A P mx n F p:=by
   rintro ⟨j,_,he,_⟩;rw [he] at hlt
   exact lt_irrefl A C _ (lt_trans A C _ _ _ hlt (queryBeyond A P mx j))
 simp [QV,nOneNe A P,hmark,hhit,markedV,hn,scanV]

include P in
theorem roundEnter(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hf:QFrame A P q b n T i (num M 13) (A.succ n) (A.succ mx) mx n (oneA A) F W):
 RoundFrame A P q b n T (sc M i) (num M 14) (A.succ n) mx mx n F W:=by
 have h:=stillPhysical A P ρ q b n T i e W F 13 0 2 14 2 2 2 0
   (scanH A (A.succ mx)) (RoundH A P mx) (QV A P mx n (oneA A) F) (RoundV A P mx n F)
   ctx ht (by decide) (by decide) (by decide) roundTable
   (by simp [QV,scanH,show num M 0=A.zero by rfl])
   (by rw [scanHOne A P];exact queryLeftMarker3431 A P mx n F (oneA A))
   (by simp [scanH,RoundH];exact Or.inr (Or.inr ⟨rfl,by rw [numSucc2973 A P 0,scEq3005 A P];rfl⟩))
   (by simp [scanH,RoundH,nOneNe A P];exact Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩)
   (by intro p hp;by_cases he:p=A.zero <;> simp [scanH,RoundV,QV,he,show num M 0=A.zero by rfl])
   (by intro p hp;rw [scanHOne A P];constructor
       · intro he;subst p;simpa [RoundV,nOneNe A P] using queryLeftMarker3431 A P mx n F (oneA A)
       · intro _;simp [RoundV,nOneNe A P])
   hf
 unfold staticDestV at h
 rw [roundTable.1,if_pos (by decide :14<68)] at h
 exact h

include P in
theorem metaEcho(ρ:A.Env)(q b n T i e W F mx h h':A.α)(v d mv:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hv:v<3)(hd:d<68)
 (tab:StillTable 14 0 v d 0 v 1 mv)
 (hread:QV A P mx n (oneA A) F (num M 1) h=num M v)
 (hm:moveI M h h' (num M mv))
 (hf:RoundFrame A P q b n T i (num M 14) (A.succ n) h mx n F W):
 RoundFrame A P q b n T (sc M i) (num M d) (A.succ n) h' mx n F W:=by
 have hn:A.succ A.zero≠A.zero:=by intro he;exact lt_irrefl A C _ (he ▸ succ_pos A C _)
 have hstep:=stillPhysical A P ρ q b n T i e W F 14 0 v d 0 v 1 mv
   (RoundH A P h) (RoundH A P h') (RoundV A P mx n F) (RoundV A P mx n F)
   ctx ht (by decide) (by decide) hv tab
   (by simp [RoundH,RoundV,nOneNe A P,show num M 0=A.zero by rfl])
   (by simpa [RoundH,RoundV,nOneNe A P] using hread)
   (by simp [RoundH];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩))
   (by simpa [RoundH,nOneNe A P] using hm)
   (by intro p hp;constructor
       · intro he;subst p;simp [RoundH,RoundV,nOneNe A P,show num M 0=A.zero by rfl]
       · intro _;rfl)
   (by intro p hp;constructor
       · intro he;subst p;simpa [RoundH,RoundV,nOneNe A P] using hread
       · intro _;rfl)
   hf
 unfold staticDestV at hstep
 rw [tab.1,if_pos hd] at hstep
 exact hstep

include P in
theorem metaLeft(ρ:A.Env)(q b n T i e W F mx p:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hp:leP A (A.succ p) mx)
 (hf:RoundFrame A P q b n T i (num M 14) (A.succ n) (A.succ p) mx n F W):
 RoundFrame A P q b n T (sc M i) (num M 14) (A.succ n) p mx n F W:=by
 exact metaEcho A P ρ q b n T i e W F mx _ _ 1 14 0 ctx ht (by decide) (by decide) (metaTable 1 (by decide))
  ((metaRead A P mx n F _ hp).trans (widthCellOne A P _ _ (succ_pos A C _) hp))
  (Or.inl ⟨rfl,Or.inr (scEq3005 A P _).symm⟩) hf

include P in
theorem metaMarker(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hf:RoundFrame A P q b n T i (num M 14) (A.succ n) A.zero mx n F W):
 RoundFrame A P q b n T (sc M i) (num M 15) (A.succ n) (A.succ A.zero) mx n F W:=by
 exact metaEcho A P ρ q b n T i e W F mx _ _ 2 15 2 ctx ht (by decide) (by decide) (metaTable 2 (by decide))
  ((metaRead A P mx n F _ (zero_le A C _)).trans (by simp [widthCell]))
  (Or.inr (Or.inr ⟨rfl,(scEq3005 A P _).symm⟩)) hf

#print axioms metaRead
#print axioms roundEnter
#print axioms metaEcho
#print axioms metaLeft
#print axioms metaMarker
end ATG.PAResearch.A3433
