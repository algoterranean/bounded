import QDefs3431
import FrameSyntax3409
namespace ATG.PAResearch.ROOT3431
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356 ATG.PAResearch.A3377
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

def copyHitD3431(mx k F p:PATerm):DFormula:=
 .ex (dand (dlt (.var 0) (liftT k))
   (dand (.eq (liftT p) (.add (.succ (.succ (liftT mx))) (.var 0)))
    (bitD (liftT F) (.var 0))))
def queryMarkerD3431(mx k sealed p:PATerm):DFormula:=
 dand (.eq sealed (coeffT3356 1)) (.eq p (.add (.succ (.succ mx)) k))
def markedPairD3431(W pos mx p:PATerm):DFormula:=
 dand (.imp (.eq p (.succ mx)) (pairD3356 W pos (coeffT3356 2)))
      (.imp (.neg (.eq p (.succ mx))) (widthPairD W pos p mx))
def queryPairD3431(W pos mx k sealed F p:PATerm):DFormula:=
 let mark:=queryMarkerD3431 mx k sealed p
 let hit:=copyHitD3431 mx k F p
 dand (.imp mark (pairD3356 W pos (coeffT3356 2)))
  (dand (.imp (dand (.neg mark) hit) (pairD3356 W pos (coeffT3356 1)))
       (.imp (dand (.neg mark) (.neg hit)) (markedPairD3431 W pos mx p)))

include P in
theorem copyHitExact3431(ρ:A.Env)(mx k F p:PATerm):
    feval E ρ (copyHitD3431 mx k F p)↔
    copyHit3431 A P (teval E ρ mx) (teval E ρ k) (teval E ρ F) (teval E ρ p):=by
  unfold copyHitD3431 copyHit3431
  change (∃i,feval E (Arithmetic.push i ρ) (dand _ _))↔_
  apply exists_congr;intro i
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
  simp only [Arithmetic.feval,Arithmetic.teval,Arithmetic.liftT_eval,queryBase3431]
  rfl
include P in
theorem queryMarkerExact3431(ρ:A.Env)(mx k sealed p:PATerm):
    feval E ρ (queryMarkerD3431 mx k sealed p)↔
    (teval E ρ sealed=oneA A∧teval E ρ p=A.add (queryBase3431 A (teval E ρ mx)) (teval E ρ k)):=by
  unfold queryMarkerD3431 queryBase3431
  simp only [Arithmetic.dand_eval,Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P]
  rw [show num M 1=oneA A from zero_add A C _]
  rfl
include P in
theorem markedPairExact3431(ρ:A.Env)(W pos mx p:PATerm):
    feval E ρ (markedPairD3431 W pos mx p)↔
    pairAtI M (teval E ρ W) (teval E ρ pos) (markedV A P (teval E ρ mx) (num M 1) (teval E ρ p)):=by
  unfold markedPairD3431 markedV scanV
  simp only [Arithmetic.dand_eval,Arithmetic.feval,pairDExact3356 A P,widthPairExact A P,Arithmetic.teval,coeffTExact3356 A P,nOneNe A P,if_false,true_and]
  change ((teval E ρ p=A.succ (teval E ρ mx)→pairAtI M (teval E ρ W) (teval E ρ pos) (num M 2))∧
    (teval E ρ p≠A.succ (teval E ρ mx)→pairAtI M (teval E ρ W) (teval E ρ pos) (widthCell A P (teval E ρ mx) (teval E ρ p))))↔_
  by_cases he:teval E ρ p=A.succ (teval E ρ mx) <;> simp [he,nOneNe A P]
include P in
theorem queryPairExact3431(ρ:A.Env)(W pos mx k sealed F p:PATerm):
    feval E ρ (queryPairD3431 W pos mx k sealed F p)↔
    pairAtI M (teval E ρ W) (teval E ρ pos)
      (QV A P (teval E ρ mx) (teval E ρ k) (teval E ρ sealed) (teval E ρ F) (num M 1) (teval E ρ p)):=by
  unfold queryPairD3431 QV
  simp only [Arithmetic.dand_eval,Arithmetic.feval,pairDExact3356 A P,queryMarkerExact3431 A P,
    copyHitExact3431 A P,markedPairExact3431 A P,coeffTExact3356 A P,nOneNe A P,if_false]
  split_ifs <;> simp_all

-- Free [q,b,n,T,row,s,ip,h,mx,k,sealed,F,W].
def queryFrameD3431:DFormula:=
  dand (dle (.var 7) (.var 3))
  (dand (bitD (.var 12) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
  (dand (bitD (.var 12) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)))
  (dand (bitD (.var 12) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero .zero))
  (dand (bitD (.var 12) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 7)))
  (dand (bitD (.var 12) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
    (.all (.imp (dle (.var 0) (.var 4))
      (dand (pairD3356 (.var 13) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) .zero)
        (queryPairD3431 (.var 13) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0))
          (.var 9) (.var 10) (.var 11) (.var 12) (.var 0))))))))))
def QDirectFrame(q b n T row s ip h mx k sealed F W:A.α):Prop:=
 leP A h T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
 (M).bit (sHeadAt M q b n T row A.zero A.zero) W∧
 (M).bit (sHeadAt M q b n T row (num M 1) h) W∧
 (M).bit (sOutLen M q b n T row A.zero) W∧
 ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero∧
 pairAtI M W (sCellAt M q b n T row (num M 1) p) (QV A P mx k sealed F (num M 1) p)
include P in
theorem queryFrameDExact3431(ρ:A.Env):
    feval E ρ queryFrameD3431↔QDirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12):=by
  unfold queryFrameD3431 QDirectFrame
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E _ (dand _ _))↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,pairDExact3356 A P,queryPairExact3431 A P,cellTExact A P,cellTExact A P]
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  rfl

include P in
theorem directQueryFrameExact3431(q b n T row s ip h mx k sealed F W:A.α):
    QDirectFrame A P q b n T row s ip h mx k sealed F W↔QFrame A P q b n T row s ip h mx k sealed F W:=by
  unfold QDirectFrame QFrame SFrame
  constructor
  · rintro ⟨hh,hS,hI,h0,h1,hOut,hCells⟩
    refine ⟨⟨hS,hI,?_⟩,hOut⟩
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · exact ⟨by simp [scanH,zero_le A C],by simpa [scanH] using h0,fun p hp=>by simpa [QV] using (hCells p hp).1⟩
    · have hn:=nOneNe A P
      exact ⟨by simpa [scanH,hn] using hh,by simpa [scanH,hn] using h1,fun p hp=>(hCells p hp).2⟩
  · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
    have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
    have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
    have hn:=nOneNe A P
    exact ⟨by simpa [scanH,hn] using h1.1,hS,hI,
      by simpa [scanH] using h0.2.1,by simpa [scanH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [QV] using h0.2.2 p hp,h1.2.2 p hp⟩⟩
include P in
theorem queryFrameExact3431(ρ:A.Env):
    feval E ρ queryFrameD3431↔QFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12):=
  (queryFrameDExact3431 A P ρ).trans (directQueryFrameExact3431 A P _ _ _ _ _ _ _ _ _ _ _ _ _)
#print axioms copyHitExact3431
#print axioms queryMarkerExact3431
#print axioms markedPairExact3431
#print axioms queryPairExact3431
#print axioms queryFrameDExact3431
#print axioms directQueryFrameExact3431
#print axioms queryFrameExact3431
end ATG.PAResearch.ROOT3431
