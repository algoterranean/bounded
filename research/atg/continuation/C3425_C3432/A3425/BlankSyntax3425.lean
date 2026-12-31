import InputBack3425
import FrameSyntax3409
namespace ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3409
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C


noncomputable def markedCell(mx p:A.α):A.α:=if p=A.succ mx then num M 2 else widthCell A P mx p

def markedPairD(W pos p mx:PATerm):DFormula:=
 dand (.imp (.eq p (.succ mx)) (pairD3356 W pos (coeffT3356 2)))
      (.imp (.neg (.eq p (.succ mx))) (widthPairD W pos p mx))
include P in
theorem markedPairExact(ρ:A.Env)(W pos p mx:PATerm):
 feval E ρ (markedPairD W pos p mx)↔pairAtI M (teval E ρ W) (teval E ρ pos) (markedCell A P (teval E ρ mx) (teval E ρ p)):=by
 unfold markedPairD markedCell
 simp only [Arithmetic.dand_eval,pairDExact3356 A P,widthPairExact A P,Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P]
 change ((teval E ρ p=A.succ (teval E ρ mx)→_)∧(¬teval E ρ p=A.succ (teval E ρ mx)→_))↔_; by_cases he:teval E ρ p=A.succ (teval E ρ mx) <;> simp [he]

def blankFrameD:DFormula:=
  dand (dle (.var 7) (.var 3))
  (dand (bitD (.var 9) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
  (dand (bitD (.var 9) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)))
  (dand (bitD (.var 9) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero .zero))
  (dand (bitD (.var 9) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 7)))
  (dand (bitD (.var 9) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
    (.all (.imp (dle (.var 0) (.var 4))
      (dand (pairD3356 (.var 10) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) .zero)
        (markedPairD (.var 10) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0)) (.var 0) (.var 9))))))))))

def BlankDirectFrame(q b n T row s ip h mx W:A.α):Prop:=
  leP A h T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
  (M).bit (sHeadAt M q b n T row A.zero A.zero) W∧(M).bit (sHeadAt M q b n T row (num M 1) h) W∧
  (M).bit (sOutLen M q b n T row A.zero) W∧
  ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero∧
    pairAtI M W (sCellAt M q b n T row (num M 1) p) (markedCell A P mx p)

include P in
theorem blankFrameDExact(ρ:A.Env):feval E ρ blankFrameD↔BlankDirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9):=by
  unfold blankFrameD BlankDirectFrame
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E _ (dand _ _))↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,pairDExact3356 A P,markedPairExact A P,cellTExact A P,cellTExact A P]
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  rfl

include P in
theorem blankDirectExact(q b n T row s ip h mx W:A.α):BlankDirectFrame A P q b n T row s ip h mx W↔(SFrame A P q b n T row s ip W (scanH A h) (markedV A P mx)∧(M).bit (sOutLen M q b n T row A.zero) W):=by
  unfold BlankDirectFrame SFrame
  constructor
  · rintro ⟨hh,hS,hI,h0,h1,hOut,hCells⟩
    refine ⟨⟨hS,hI,?_⟩,hOut⟩
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · exact ⟨by simp [scanH,zero_le A C],by simpa [scanH] using h0,fun p hp=>by simpa [markedV,scanV] using (hCells p hp).1⟩
    · have hn:=nOneNe A P
      exact ⟨by simpa [scanH,hn] using hh,by simpa [scanH,hn] using h1,fun p hp=>by simpa [markedV,scanV,hn,markedCell] using (hCells p hp).2⟩
  · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
    have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
    have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
    have hn:=nOneNe A P
    exact ⟨by simpa [scanH,hn] using h1.1,hS,hI,
      by simpa [scanH] using h0.2.1,by simpa [scanH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [markedV,scanV] using h0.2.2 p hp,by simpa [markedV,scanV,hn,markedCell] using h1.2.2 p hp⟩⟩


#print axioms markedPairExact
#print axioms blankFrameDExact
#print axioms blankDirectExact
end ATG.PAResearch.A3425
