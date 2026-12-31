import Canonical3409
import RowLiteral3356
namespace ATG.PAResearch.A3409
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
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

def headBaseT(q n:PATerm):PATerm:=.add (.add q (coeffT3356 2)) (.add n (coeffT3356 2))
def cellBaseT(q n T:PATerm):PATerm:=.add (headBaseT q n) (.mul (coeffT3356 2) (.succ T))
def outBaseT(q n T:PATerm):PATerm:=.add (cellBaseT q n T) (.mul (coeffT3356 4) (.succ T))
def rowBaseT(q b n T row:PATerm):PATerm:=.add (.mul (.add q (coeffT3356 2)) b)
  (.mul row (.add (outBaseT q n T) (.mul (coeffT3356 2) (.succ T))))
def stateT(q b n T row s:PATerm):PATerm:=.add (rowBaseT q b n T row) s
def inputT(q b n T row ip:PATerm):PATerm:=.add (rowBaseT q b n T row) (.add (.add q (coeffT3356 2)) ip)
def headT(q b n T row j h:PATerm):PATerm:=.add (rowBaseT q b n T row) (.add (headBaseT q n) (.add (.mul j (.succ T)) h))
def cellT(q b n T row j p:PATerm):PATerm:=.add (rowBaseT q b n T row) (.add (cellBaseT q n T) (.mul (coeffT3356 2) (.add (.mul j (.succ T)) p)))
def outLenT(q b n T row l:PATerm):PATerm:=.add (rowBaseT q b n T row) (.add (outBaseT q n T) l)

include P in
theorem stateTExact(ρ:A.Env)(q b n T row s:PATerm):teval E ρ (stateT q b n T row s)=
    sStateAt M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ s):=by
  simp only [stateT,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sStateAt,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
  rfl
include P in
theorem inputTExact(ρ:A.Env)(q b n T row ip:PATerm):teval E ρ (inputT q b n T row ip)=
    sInputAt M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ ip):=by
  simp only [inputT,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sInputAt,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
  rfl
include P in
theorem headTExact(ρ:A.Env)(q b n T row j h:PATerm):teval E ρ (headT q b n T row j h)=
    sHeadAt M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ j) (teval E ρ h):=by
  simp only [headT,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sHeadAt,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
  rfl
include P in
theorem cellTExact(ρ:A.Env)(q b n T row j p:PATerm):teval E ρ (cellT q b n T row j p)=
    sCellAt M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ j) (teval E ρ p):=by
  simp only [cellT,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sCellAt,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
  rfl
include P in
theorem outLenTExact(ρ:A.Env)(q b n T row l:PATerm):teval E ρ (outLenT q b n T row l)=
    sOutLen M (teval E ρ q) (teval E ρ b) (teval E ρ n) (teval E ρ T) (teval E ρ row) (teval E ρ l):=by
  simp only [outLenT,rowBaseT,outBaseT,cellBaseT,headBaseT,Arithmetic.teval,coeffTExact3356 A P,sOutLen,sRowBase,sRowSize,sOutBase,sCellBase,sHeadBase,scEq3005 A P]
  rfl

-- Literal physical cell pair with value determined by unary metadata.
def widthPairD(W pos p mx:PATerm):DFormula:=
  dand (.imp (.eq p .zero) (pairD3356 W pos (coeffT3356 2)))
  (dand (.imp (dand (.neg (.eq p .zero)) (dle p mx)) (pairD3356 W pos (coeffT3356 1)))
    (.imp (dand (.neg (.eq p .zero)) (.neg (dle p mx))) (pairD3356 W pos .zero)))
include P in
theorem widthPairExact(ρ:A.Env)(W pos p mx:PATerm):
    feval E ρ (widthPairD W pos p mx)↔pairAtI M (teval E ρ W) (teval E ρ pos) (widthCell A P (teval E ρ mx) (teval E ρ p)):=by
  unfold widthPairD widthCell
  simp only [Arithmetic.dand_eval,pairDExact3356 A P,Arithmetic.dle_eval E H,Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P]
  change ((teval E ρ p=A.zero→pairAtI M (teval E ρ W) (teval E ρ pos) (num M 2))∧
    (teval E ρ p≠A.zero∧leP A (teval E ρ p) (teval E ρ mx)→pairAtI M (teval E ρ W) (teval E ρ pos) (num M 1))∧
    (teval E ρ p≠A.zero∧¬leP A (teval E ρ p) (teval E ρ mx)→pairAtI M (teval E ρ W) (teval E ρ pos) A.zero))↔_
  split_ifs <;> simp_all

-- free [q,b,n,T,row,state,ip,head1,maxRun,W]. This direct literal frame
-- contains exact head/cell predicates for both genuine physical tapes.
def frameD:DFormula:=
  dand (dle (.var 7) (.var 3))
  (dand (bitD (.var 9) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
  (dand (bitD (.var 9) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)))
  (dand (bitD (.var 9) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero .zero))
  (dand (bitD (.var 9) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 7)))
  (dand (bitD (.var 9) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero))
    (.all (.imp (dle (.var 0) (.var 4))
      (dand (pairD3356 (.var 10) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) .zero)
        (widthPairD (.var 10) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0)) (.var 0) (.var 9))))))))))

def DirectFrame(q b n T row s ip h mx W:A.α):Prop:=
  leP A h T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
  (M).bit (sHeadAt M q b n T row A.zero A.zero) W∧(M).bit (sHeadAt M q b n T row (num M 1) h) W∧
  (M).bit (sOutLen M q b n T row A.zero) W∧
  ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) A.zero∧
    pairAtI M W (sCellAt M q b n T row (num M 1) p) (widthCell A P mx p)

include P in
theorem frameDExact(ρ:A.Env):feval E ρ frameD↔DirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9):=by
  unfold frameD DirectFrame
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  change (∀p,feval E (Arithmetic.push p ρ) (dle _ _)→feval E _ (dand _ _))↔_
  apply forall_congr';intro p
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,pairDExact3356 A P,widthPairExact A P,cellTExact A P,cellTExact A P]
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  rfl

include P in
theorem directFrameExact(q b n T row s ip h mx W:A.α):DirectFrame A P q b n T row s ip h mx W↔WidthFrame A P q b n T row s ip h mx W:=by
  unfold DirectFrame WidthFrame SFrame
  constructor
  · rintro ⟨hh,hS,hI,h0,h1,hOut,hCells⟩
    refine ⟨⟨hS,hI,?_⟩,hOut⟩
    intro j hj
    rcases finiteTape A P j hj with rfl|rfl
    · exact ⟨by simp [scanH,zero_le A C],by simpa [scanH] using h0,fun p hp=>by simpa [scanV] using (hCells p hp).1⟩
    · have hn:=nOneNe A P
      exact ⟨by simpa [scanH,hn] using hh,by simpa [scanH,hn] using h1,fun p hp=>by simpa [scanV,hn] using (hCells p hp).2⟩
  · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
    have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
    have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
    have hn:=nOneNe A P
    exact ⟨by simpa [scanH,hn] using h1.1,hS,hI,
      by simpa [scanH] using h0.2.1,by simpa [scanH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [scanV] using h0.2.2 p hp,by simpa [scanV,hn] using h1.2.2 p hp⟩⟩

#print axioms stateTExact
#print axioms inputTExact
#print axioms headTExact
#print axioms cellTExact
#print axioms outLenTExact
#print axioms widthPairExact
#print axioms frameDExact
#print axioms directFrameExact
end ATG.PAResearch.A3409
