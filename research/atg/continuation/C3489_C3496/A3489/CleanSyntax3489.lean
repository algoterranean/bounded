import ScanClean3489
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

open ATG.PAResearch.A3481


local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- [q,b,n,T,row,s,ip,p,h,mx,K,U,r,a,B,out,W,base,cut]
def scratchKeepD3489(W cur old x cut:PATerm):DFormula:=
 dand (.imp (dle x cut) (.ex (dand (pairD3356 (liftT W) (liftT old) (.var 0))
     (pairD3356 (liftT W) (liftT cur) (.var 0)))))
  (.imp (.neg (dle x cut)) (pairD3356 W cur .zero))
include P in
theorem scratchKeepExact3489(ρ:A.Env)(W cur old x cut:PATerm)(v:A.α)
 (hbase:pairAtI M (teval E ρ W) (teval E ρ old) v):
 feval E ρ (scratchKeepD3489 W cur old x cut)↔
 pairAtI M (teval E ρ W) (teval E ρ cur) (if leP A (teval E ρ x) (teval E ρ cut) then v else A.zero):=by
 unfold scratchKeepD3489
 rw [Arithmetic.dand_eval]
 change ((feval E ρ (dle x cut)→∃z,feval E (Arithmetic.push z ρ) (dand _ _))∧
   (¬feval E ρ (dle x cut)→feval E ρ (pairD3356 W cur .zero)))↔_
 rw [Arithmetic.dle_eval E H,pairDExact3356 A P]
 change ((leP A (teval E ρ x) (teval E ρ cut)→∃z,feval E (Arithmetic.push z ρ) (dand _ _))∧
   (¬leP A (teval E ρ x) (teval E ρ cut)→pairAtI M (teval E ρ W) (teval E ρ cur) A.zero))↔_
 by_cases h:leP A (teval E ρ x) (teval E ρ cut)
 · simp only [h,if_pos,true_implies,not_true_eq_false,false_implies,and_true]
   constructor
   · rintro ⟨z,hz⟩
     rw [Arithmetic.dand_eval,pairDExact3356 A P,pairDExact3356 A P] at hz
     simp only [Arithmetic.liftT_eval,Arithmetic.teval] at hz
     have he:=pairUnique3229 A P _ _ _ _ hz.1 hbase
     rw [he] at hz;exact hz.2
   · intro hv;refine ⟨v,?_⟩
     rw [Arithmetic.dand_eval,pairDExact3356 A P,pairDExact3356 A P]
     simpa only [Arithmetic.liftT_eval,Arithmetic.teval] using And.intro hbase hv
 · simp [h,Arithmetic.teval]

def cleanFrameD3489:DFormula:=
 dand (dle (.var 7) (.var 3)) (dand (dle (.var 8) (.var 3))
 (dand (bitD (.var 16) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
 (dand (bitD (.var 16) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)))
 (dand (bitD (.var 16) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero (.var 7)))
 (dand (bitD (.var 16) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 8)))
 (dand (bitD (.var 16) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 15)))
 (.all (.imp (dle (.var 0) (.var 4)) (dand
   (scratchKeepD3489 (.var 17) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0))
     (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 18) .zero (.var 0)) (.var 0) (.var 19))
   (appendPairD3447 (.var 17) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0))
     (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (coeffT3356 1) (.var 0)))))))))))
def CleanDirect3489(ρ:A.Env)(V:A.α→A.α):Prop:=
 leP A (ρ 7) (ρ 3)∧leP A (ρ 8) (ρ 3)∧
 (M).bit (sStateAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5)) (ρ 16)∧
 (M).bit (sInputAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 6)) (ρ 16)∧
 (M).bit (sHeadAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) A.zero (ρ 7)) (ρ 16)∧
 (M).bit (sHeadAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (num M 1) (ρ 8)) (ρ 16)∧
 (M).bit (sOutLen M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 15)) (ρ 16)∧
 ∀x,leP A x (ρ 3)→
 pairAtI M (ρ 16) (sCellAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) A.zero x) (if leP A x (ρ 18) then V x else A.zero)∧
 pairAtI M (ρ 16) (sCellAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (num M 1) x)
 (AppendV A P (ρ 9) (ρ 10) (ρ 11) A.zero (ρ 12) (ρ 13) (ρ 14) (oneA A) (num M 1) x)
include P in
theorem cleanDirectExact3489(ρ:A.Env)(V:A.α→A.α)
 (hbase:∀x,leP A x (ρ 3)→pairAtI M (ρ 16) (sCellAt M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 17) A.zero x) (V x)):
 feval E ρ cleanFrameD3489↔CleanDirect3489 A P ρ V:=by
 unfold cleanFrameD3489 CleanDirect3489
 simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q,stateTExact A P,inputTExact A P,headTExact A P,outLenTExact A P,Arithmetic.teval,coeffTExact3356 A P]
 iterate 7 apply and_congr Iff.rfl
 change (∀x,feval E (Arithmetic.push x ρ) (dle _ _)→feval E _ (dand _ _))↔_
 apply forall_congr';intro x
 rw [Arithmetic.dle_eval E H]
 change (leP A x (ρ 3)→_)↔_
 apply imp_congr_ctx Iff.rfl;intro hx
 rw [Arithmetic.dand_eval,scratchKeepExact3489 A P _ _ _ _ _ _ (V x),appendPairExact3447 A P]
 · simp only [cellTExact A P,Arithmetic.teval,coeffTExact3356 A P]
   rw [show num M 1=oneA A from zero_add A C _]
   rfl
 · simpa only [cellTExact A P,Arithmetic.teval] using hbase x hx

include P in
theorem cleanDirectFrame3489(ρ:A.Env)(V:A.α→A.α):
 CleanDirect3489 A P ρ V↔
 SFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 16)
  (CountH A (ρ 7) (ρ 8)) (wipeV3489 A P V (ρ 18) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14))∧
 (M).bit (sOutLen M (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 15)) (ρ 16):=by
 unfold CleanDirect3489 SFrame
 constructor
 · rintro ⟨hp,hh,hS,hI,h0,h1,hOut,hCells⟩
   refine ⟨⟨hS,hI,?_⟩,hOut⟩
   intro j hj;rcases finiteTape A P j hj with rfl|rfl
   · exact ⟨by simpa [CountH] using hp,by simpa [CountH] using h0,fun x hx=>by simpa [wipeV3489] using (hCells x hx).1⟩
   · exact ⟨by simpa [CountH,nOneNe A P] using hh,by simpa [CountH,nOneNe A P] using h1,
       fun x hx=>by simpa [wipeV3489,ClearV,nOneNe A P] using (hCells x hx).2⟩
 · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
   have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
   have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
   exact ⟨by simpa [CountH] using h0.1,by simpa [CountH,nOneNe A P] using h1.1,hS,hI,
     by simpa [CountH] using h0.2.1,by simpa [CountH,nOneNe A P] using h1.2.1,hOut,
     fun x hx=>⟨by simpa [wipeV3489] using h0.2.2 x hx,by simpa [wipeV3489,ClearV,nOneNe A P] using h1.2.2 x hx⟩⟩
#print axioms scratchKeepExact3489
#print axioms cleanDirectExact3489
#print axioms cleanDirectFrame3489
end ATG.PAResearch.A3489
