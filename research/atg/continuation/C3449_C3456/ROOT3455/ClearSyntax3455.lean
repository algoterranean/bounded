import ClearDefs3455
import AppendSyntax3447
import QuerySyntax3431
namespace ATG.PAResearch.ROOT3455
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356 ATG.PAResearch.A3377 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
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

-- Free [q,b,n,T,row,s,ip,h,mx,k,F,r,a,B,out,W].
def clearFrameD3455:DFormula:=
 dand (dle (.var 7) (.var 3)) (dand (bitD (.var 15) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) (dand (bitD (.var 15) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6))) (dand (bitD (.var 15) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero .zero)) (dand (bitD (.var 15) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 7))) (dand (bitD (.var 15) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 14))) (.all (.imp (dle (.var 0) (.var 4)) (dand (pairD3356 (.var 16) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) .zero) (appendPairD3447 (.var 16) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0)) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (coeffT3356 1) (.var 0))))))))))
def ClearDirectFrame(q b n T row s ip h mx k F r a B out W:A.α):Prop:=
 leP A h T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
 (M).bit (sHeadAt M q b n T row A.zero A.zero) W∧
 (M).bit (sHeadAt M q b n T row (num M 1) h) W∧
 (M).bit (sOutLen M q b n T row out) W∧
 ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero∧
 pairAtI M W (sCellAt M q b n T row (num M 1) p) (AppendV A P mx k F A.zero r a B (oneA A) (num M 1) p)

include P in
theorem clearFrameDExact3455(ρ:A.Env):
 feval E ρ clearFrameD3455↔ClearDirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15):=by
 unfold clearFrameD3455 ClearDirectFrame
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 apply and_congr Iff.rfl
 change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E _ (dand _ _))↔_
 apply forall_congr';intro p
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,pairDExact3356 A P,appendPairExact3447 A P,cellTExact A P,cellTExact A P]
 simp only [Arithmetic.teval,coeffTExact3356 A P]
 rw [show num M 1=oneA A from zero_add A C _]
 rfl

include P in
theorem directClearFrameExact3455(q b n T row s ip h mx k F r a B out W:A.α):
 ClearDirectFrame A P q b n T row s ip h mx k F r a B out W↔ClearFrame A P q b n T row s ip h mx k F r a B out W:=by
 unfold ClearDirectFrame ClearFrame SFrame
 constructor
 · rintro ⟨hh,hS,hI,h0,h1,hOut,hCells⟩
   refine ⟨⟨hS,hI,?_⟩,hOut⟩
   intro j hj
   rcases finiteTape A P j hj with rfl|rfl
   · exact ⟨by simp [CountH,zero_le A C],by simpa [CountH] using h0,fun p hp=>by simpa [ClearV] using (hCells p hp).1⟩
   · have hn:=nOneNe A P
     exact ⟨by simpa [CountH,hn] using hh,by simpa [CountH,hn] using h1,fun p hp=>by simpa [ClearV,hn] using (hCells p hp).2⟩
 · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
   have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
   have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
   have hn:=nOneNe A P
   exact ⟨by simpa [CountH,hn] using h1.1,hS,hI,
      by simpa [CountH] using h0.2.1,by simpa [CountH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [ClearV] using h0.2.2 p hp,by simpa [ClearV,hn] using h1.2.2 p hp⟩⟩
include P in
theorem clearFrameExact3455(ρ:A.Env):
 feval E ρ clearFrameD3455↔ClearFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15):=
 (clearFrameDExact3455 A P ρ).trans (directClearFrameExact3455 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
#print axioms clearFrameDExact3455
#print axioms directClearFrameExact3455
#print axioms clearFrameExact3455
end ATG.PAResearch.ROOT3455
