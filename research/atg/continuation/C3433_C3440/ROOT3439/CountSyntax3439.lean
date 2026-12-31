import CountDefs3439
import RoundSyntax3439
import QuerySyntax3431
namespace ATG.PAResearch.ROOT3439
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356 ATG.PAResearch.A3377 ATG.PAResearch.ROOT3431
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

def consumedD3439(p r:PATerm):DFormula:=
 dand (.neg (.eq p .zero)) (dle p r)
def consumedPairD3439(W pos mx k F r p:PATerm):DFormula:=
 dand (.imp (consumedD3439 p r) (pairD3356 W pos .zero))
      (.imp (.neg (consumedD3439 p r)) (queryPairD3431 W pos mx k (coeffT3356 1) F p))
include P in
theorem consumedPairExact3439(ρ:A.Env)(W pos mx k F r p:PATerm):
 feval E ρ (consumedPairD3439 W pos mx k F r p)↔
 pairAtI M (teval E ρ W) (teval E ρ pos)
 (CountV A P (teval E ρ mx) (teval E ρ k) (teval E ρ F) A.zero (teval E ρ r) (num M 1) (teval E ρ p)):=by
 unfold consumedPairD3439 consumedD3439 CountV
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.feval,Arithmetic.teval,pairDExact3356 A P,queryPairExact3431 A P,coeffTExact3356 A P,nOneNe A P,if_false]
 change (((teval E ρ p≠A.zero∧leP A (teval E ρ p) (teval E ρ r))→pairAtI M (teval E ρ W) (teval E ρ pos) A.zero)∧
  (¬(teval E ρ p≠A.zero∧leP A (teval E ρ p) (teval E ρ r))→pairAtI M (teval E ρ W) (teval E ρ pos) (QV A P (teval E ρ mx) (teval E ρ k) (num M 1) (teval E ρ F) (num M 1) (teval E ρ p))))↔_
 rw [show num M 1=oneA A from zero_add A C _]
 split_ifs <;> simp_all

-- Free [q,b,n,T,row,s,ip,h0,h1,mx,k,F,c,r,out,W].
def countFrameD3439:DFormula:=
 dand (dle (.var 7) (.var 3)) (dand (dle (.var 8) (.var 3)) (dand (bitD (.var 15) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) (dand (bitD (.var 15) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6))) (dand (bitD (.var 15) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero (.var 7))) (dand (bitD (.var 15) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 8))) (dand (bitD (.var 15) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 14))) (.all (.imp (dle (.var 0) (.var 4)) (dand (widthPairD (.var 16) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) (.var 0) (.var 13)) (consumedPairD3439 (.var 16) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0)) (.var 10) (.var 11) (.var 12) (.var 14) (.var 0)))))))))))
def CountDirectFrame(q b n T row s ip h0 h1 mx k F c r out W:A.α):Prop:=
 leP A h0 T∧leP A h1 T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
 (M).bit (sHeadAt M q b n T row A.zero h0) W∧
 (M).bit (sHeadAt M q b n T row (num M 1) h1) W∧
 (M).bit (sOutLen M q b n T row out) W∧
 ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) (widthCell A P c p)∧
 pairAtI M W (sCellAt M q b n T row (num M 1) p) (CountV A P mx k F A.zero r (num M 1) p)
include P in
theorem countFrameDExact3439(ρ:A.Env):
 feval E ρ countFrameD3439↔CountDirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15):=by
 unfold countFrameD3439 CountDirectFrame
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E _ (dand _ _))↔_
 apply forall_congr';intro p
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,widthPairExact A P,consumedPairExact3439 A P,cellTExact A P,cellTExact A P]
 simp only [Arithmetic.teval,coeffTExact3356 A P]
 rfl
include P in
theorem directCountFrameExact3439(q b n T row s ip h0 h1 mx k F c r out W:A.α):
 CountDirectFrame A P q b n T row s ip h0 h1 mx k F c r out W↔CountFrame A P q b n T row s ip h0 h1 mx k F c r out W:=by
 unfold CountDirectFrame CountFrame SFrame
 constructor
 · rintro ⟨hh0,hh,hS,hI,h0,h1,hOut,hCells⟩
   refine ⟨⟨hS,hI,?_⟩,hOut⟩
   intro j hj
   rcases finiteTape A P j hj with rfl|rfl
   · exact ⟨by simpa [CountH] using hh0,by simpa [CountH] using h0,fun p hp=>by simpa [CountV] using (hCells p hp).1⟩
   · have hn:=nOneNe A P
     exact ⟨by simpa [CountH,hn] using hh,by simpa [CountH,hn] using h1,fun p hp=>by simpa [CountV,hn] using (hCells p hp).2⟩
 · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
   have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
   have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
   have hn:=nOneNe A P
   exact ⟨by simpa [CountH] using h0.1,by simpa [CountH,hn] using h1.1,hS,hI,
      by simpa [CountH] using h0.2.1,by simpa [CountH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [CountV] using h0.2.2 p hp,by simpa [CountV,hn] using h1.2.2 p hp⟩⟩
include P in
theorem countFrameExact3439(ρ:A.Env):
 feval E ρ countFrameD3439↔CountFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15):=
 (countFrameDExact3439 A P ρ).trans (directCountFrameExact3439 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
#print axioms consumedPairExact3439
#print axioms countFrameDExact3439
#print axioms directCountFrameExact3439
#print axioms countFrameExact3439
end ATG.PAResearch.ROOT3439
