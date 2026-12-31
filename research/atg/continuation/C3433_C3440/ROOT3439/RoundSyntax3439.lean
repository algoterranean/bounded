import RoundDefs3439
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

def roundScratchD3439(W pos p:PATerm):DFormula:=
 dand (.imp (.eq p .zero) (pairD3356 W pos (coeffT3356 2)))
      (.imp (.neg (.eq p .zero)) (pairD3356 W pos .zero))

include P in
theorem roundScratchExact3439(ρ:A.Env)(W pos p:PATerm):
 feval E ρ (roundScratchD3439 W pos p)↔
 pairAtI M (teval E ρ W) (teval E ρ pos)
 (if teval E ρ p=A.zero then num M 2 else A.zero):=by
 unfold roundScratchD3439
 simp only [Arithmetic.dand_eval,Arithmetic.feval,Arithmetic.teval,pairDExact3356 A P,coeffTExact3356 A P]
 change ((teval E ρ p=A.zero→pairAtI M (teval E ρ W) (teval E ρ pos) (num M 2))∧
 (teval E ρ p≠A.zero→pairAtI M (teval E ρ W) (teval E ρ pos) A.zero))↔_
 by_cases hp:teval E ρ p=A.zero <;> simp [hp]

-- Free [q,b,n,T,row,s,ip,h,mx,k,F,W].
def roundFrameD3439:DFormula:=
  dand (dle (coeffT3356 1) (.var 3))
  (dand (dle (.var 7) (.var 3))
  (dand (bitD (.var 11) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
  (dand (bitD (.var 11) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)))
  (dand (bitD (.var 11) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero (coeffT3356 1)))
  (dand (bitD (.var 11) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 7)))
  (dand (bitD (.var 11) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
    (.all (.imp (dle (.var 0) (.var 4))
      (dand (roundScratchD3439 (.var 12) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) (.var 0))
        (queryPairD3431 (.var 12) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0))
          (.var 9) (.var 10) (coeffT3356 1) (.var 11) (.var 0)))))))))))
def RoundDirectFrame(q b n T row s ip h mx k F W:A.α):Prop:=
 leP A (num M 1) T∧leP A h T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
 (M).bit (sHeadAt M q b n T row A.zero (num M 1)) W∧
 (M).bit (sHeadAt M q b n T row (num M 1) h) W∧
 (M).bit (sOutLen M q b n T row A.zero) W∧
 ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) (if p=A.zero then num M 2 else A.zero)∧
 pairAtI M W (sCellAt M q b n T row (num M 1) p) (QV A P mx k (oneA A) F (num M 1) p)
include P in
theorem roundFrameDExact3439(ρ:A.Env):
 feval E ρ roundFrameD3439↔RoundDirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11):=by
 unfold roundFrameD3439 RoundDirectFrame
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
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,roundScratchExact3439 A P,queryPairExact3431 A P,cellTExact A P,cellTExact A P]
 simp only [Arithmetic.teval,coeffTExact3356 A P]
 rw [show num M 1=oneA A from zero_add A C _]
 rfl

include P in
theorem directRoundFrameExact3439(q b n T row s ip h mx k F W:A.α):
 RoundDirectFrame A P q b n T row s ip h mx k F W↔RoundFrame A P q b n T row s ip h mx k F W:=by
 unfold RoundDirectFrame RoundFrame SFrame
 constructor
 · rintro ⟨hh0,hh,hS,hI,h0,h1,hOut,hCells⟩
   refine ⟨⟨hS,hI,?_⟩,hOut⟩
   intro j hj
   rcases finiteTape A P j hj with rfl|rfl
   · exact ⟨by simpa [RoundH] using hh0,by simpa [RoundH] using h0,fun p hp=>by simpa [RoundV] using (hCells p hp).1⟩
   · have hn:=nOneNe A P
     exact ⟨by simpa [RoundH,hn] using hh,by simpa [RoundH,hn] using h1,fun p hp=>by simpa [RoundV,hn] using (hCells p hp).2⟩
 · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
   have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
   have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
   have hn:=nOneNe A P
   exact ⟨by simpa [RoundH] using h0.1,by simpa [RoundH,hn] using h1.1,hS,hI,
      by simpa [RoundH] using h0.2.1,by simpa [RoundH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [RoundV] using h0.2.2 p hp,by simpa [RoundV,hn] using h1.2.2 p hp⟩⟩

include P in
theorem roundFrameExact3439(ρ:A.Env):
 feval E ρ roundFrameD3439↔RoundFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11):=
 (roundFrameDExact3439 A P ρ).trans (directRoundFrameExact3439 A P _ _ _ _ _ _ _ _ _ _ _ _)
#print axioms roundScratchExact3439
#print axioms roundFrameDExact3439
#print axioms directRoundFrameExact3439
#print axioms roundFrameExact3439
end ATG.PAResearch.ROOT3439
