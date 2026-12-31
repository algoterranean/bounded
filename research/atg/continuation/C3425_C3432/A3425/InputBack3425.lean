import SemanticWidth3417
namespace ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

def BlankQueryFrame(q b n T row s ip mx W:A.α):Prop:=
 SFrame A P q b n T row s ip W (scanH A (A.succ (A.succ mx))) (markedV A P mx)∧
 (M).bit (sOutLen M q b n T row A.zero) W

theorem inputBackTable(a:Nat)(ha:a<4):EchoTable 10 a 0 0 (if a=0 then 11 else 10) (if a=0 then 2 else 0) 1:=by
 interval_cases a <;> unfold EchoTable <;> decide

include P in
theorem blankBeyond(mx p:A.α)(h:ltP A (A.succ mx) p):markedV A P mx (num M 1) p=A.zero:=by
 have hn:p≠A.succ mx:=by intro he;rw [he] at h;exact lt_irrefl A C _ h
 have hz:p≠A.zero:=by intro he;rw [he] at h;exact lt_irrefl A C _ (le_lt_trans A C _ _ _ (zero_le A C _) h)
 have hl:¬leP A p mx:=lt_not_le A C _ _ (lt_trans A C _ _ _ (lt_self_succ A C mx) h)
 simp [markedV,nOneNe A P,hn,scanV,widthCell,hz,hl]

include P in
theorem inputBackStep(ρ:A.Env)(q b n T i e W F ip ip' mx:A.α)(a d im:Nat)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:leP A ip (sc M n))
 (ha:a<4)(hsym:inputSymbolI M n ip (num M a) F)
 (hd:d<68)(tab:EchoTable 10 a 0 0 d im 1)
 (hm:inputMoveI M ip ip' (num M im) (sc M n))
 (hf:BlankQueryFrame A P q b n T i (num M 10) ip mx W):
 BlankQueryFrame A P q b n T (sc M i) (num M d) ip' mx W:=by
 let h:=A.succ (A.succ mx)
 have hz:markedV A P mx (num M 0) (scanH A h (num M 0))=num M 0:=by simp [markedV,scanV,show num M 0=A.zero by rfl]
 have hv:markedV A P mx (num M 1) (scanH A h (num M 1))=num M 0:=by
   rw [scanHOne A P];exact blankBeyond A P mx h (lt_self_succ A C _)
 have hh:=echoStep A P ρ q b n T i e W F ip ip' A.zero h 10 a 0 0 d im 1 (scanH A h) (markedV A P mx)
   ctx.hQ ctx.hb ctx.hWidth ctx.hq ctx.hBits ctx.hR ctx.hBody ht (by decide) ha (by decide) (by decide) hd tab hf.1 hip hsym hz hv hm
   (by rw [scanHOne A P];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) (zero_le A C _) hf.2
 rw [scanHReplace A h h] at hh
 exact hh

include P in
theorem inputBackLeft(ρ:A.Env)(q b n T i e W F p mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)(hip:leP A (A.succ p) (sc M n))
 (hf:BlankQueryFrame A P q b n T i (num M 10) (A.succ p) mx W):
 BlankQueryFrame A P q b n T (sc M i) (num M 10) p mx W:=by
 obtain ⟨a,ha,hsym⟩:=inpTotalNat A P n (A.succ p) F hip
 have hn:a≠0:=by
   intro he;subst a
   rcases hsym with h|h|⟨j,_,_,_,h|h⟩
   · have hz:A.succ p=A.zero:=h.1; exact lt_irrefl A C A.zero (hz ▸ succ_pos A C p)
   · have hh:=numInj2981 A P h.2;omega
   · have he:num M 0=num M 1:=h.2.trans (zero_add A C _).symm;have hh:=numInj2981 A P he;omega
   · have hh:=numInj2981 A P h.2;omega
 have tab:=inputBackTable a ha
 simp [hn] at tab
 exact inputBackStep A P ρ q b n T i e W F (A.succ p) p mx a 10 0 ctx ht hip ha hsym (by decide) tab
   (Or.inl ⟨rfl,Or.inr (scEq3005 A P p).symm⟩) hf

include P in
theorem inputBackMarker(ρ:A.Env)(q b n T i e W F mx:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(ht:ltP A i T)
 (hf:BlankQueryFrame A P q b n T i (num M 10) A.zero mx W):
 BlankQueryFrame A P q b n T (sc M i) (num M 11) (A.succ A.zero) mx W:=by
 apply inputBackStep A P ρ q b n T i e W F A.zero (A.succ A.zero) mx 0 11 2 ctx ht (zero_le A C _) (by decide) (Or.inl ⟨rfl,rfl⟩) (by decide) (inputBackTable 0 (by decide)) _ hf
 exact Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr (by rw [scEq3005 A P];exact succ_pos A C _),(scEq3005 A P _).symm⟩⟩)

#print axioms inputBackTable
#print axioms blankBeyond
#print axioms inputBackStep
#print axioms inputBackLeft
#print axioms inputBackMarker
end ATG.PAResearch.A3425
