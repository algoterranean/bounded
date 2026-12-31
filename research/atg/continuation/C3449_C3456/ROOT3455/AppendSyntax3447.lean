import AppendDefs3447
import CountSyntax3439
import QuerySyntax3431
namespace ATG.PAResearch.ROOT3447
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356 ATG.PAResearch.A3377 ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439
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

def appendBaseT3447(mx k:PATerm):PATerm:=.add (.succ (.succ mx)) k
def appendRangeD3447(mx k a p:PATerm):DFormula:=
 .ex (dand (dlt (.var 0) (liftT a)) (.eq (liftT p) (.add (appendBaseT3447 (liftT mx) (liftT k)) (.var 0))))
def appendHitD3447(mx k a B p:PATerm):DFormula:=
 .ex (dand (dlt (.var 0) (liftT a)) (dand (.eq (liftT p) (.add (appendBaseT3447 (liftT mx) (liftT k)) (.var 0))) (bitD (liftT B) (.var 0))))
def appendMarkerD3447(mx k a sealed p:PATerm):DFormula:=
 dand (.eq sealed (coeffT3356 1)) (.eq p (.add (appendBaseT3447 mx k) a))
def appendPairD3447(W pos mx k F r a B sealed p:PATerm):DFormula:=
 let mark:=appendMarkerD3447 mx k a sealed p
 let hit:=appendHitD3447 mx k a B p
 let range:=appendRangeD3447 mx k a p
 dand (.imp mark (pairD3356 W pos (coeffT3356 2)))
  (dand (.imp (dand (.neg mark) hit) (pairD3356 W pos (coeffT3356 1)))
   (dand (.imp (dand (.neg mark) (dand (.neg hit) range)) (pairD3356 W pos .zero))
    (.imp (dand (.neg mark) (dand (.neg hit) (.neg range))) (consumedPairD3439 W pos mx k F r p))))

include P in
theorem appendRangeExact3447(ρ:A.Env)(mx k a p:PATerm):
 feval E ρ (appendRangeD3447 mx k a p)↔
 appendRange3447 A (teval E ρ mx) (teval E ρ k) (teval E ρ a) (teval E ρ p):=by
 unfold appendRangeD3447 appendRange3447
 change (∃i,feval E (Arithmetic.push i ρ) (dand _ _))↔_
 apply exists_congr;intro i
 rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H]
 simp only [Arithmetic.feval,Arithmetic.teval,Arithmetic.liftT_eval,appendBaseT3447,appendBase3447,queryBase3431]
 rfl
include P in
theorem appendHitExact3447(ρ:A.Env)(mx k a B p:PATerm):
 feval E ρ (appendHitD3447 mx k a B p)↔
 appendHit3447 A P (teval E ρ mx) (teval E ρ k) (teval E ρ a) (teval E ρ B) (teval E ρ p):=by
 unfold appendHitD3447 appendHit3447
 change (∃i,feval E (Arithmetic.push i ρ) (dand _ _))↔_
 apply exists_congr;intro i
 rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
 simp only [Arithmetic.feval,Arithmetic.teval,Arithmetic.liftT_eval,appendBaseT3447,appendBase3447,queryBase3431]
 rfl
include P in
theorem appendMarkerExact3447(ρ:A.Env)(mx k a sealed p:PATerm):
 feval E ρ (appendMarkerD3447 mx k a sealed p)↔
 (teval E ρ sealed=oneA A∧teval E ρ p=A.add (appendBase3447 A (teval E ρ mx) (teval E ρ k)) (teval E ρ a)):=by
 unfold appendMarkerD3447 appendBase3447 queryBase3431 appendBaseT3447
 simp only [Arithmetic.dand_eval,Arithmetic.feval,Arithmetic.teval,coeffTExact3356 A P]
 rw [show num M 1=oneA A from zero_add A C _]
 rfl
include P in
theorem appendPairExact3447(ρ:A.Env)(W pos mx k F r a B sealed p:PATerm):
 feval E ρ (appendPairD3447 W pos mx k F r a B sealed p)↔
 pairAtI M (teval E ρ W) (teval E ρ pos)
 (AppendV A P (teval E ρ mx) (teval E ρ k) (teval E ρ F) A.zero (teval E ρ r) (teval E ρ a) (teval E ρ B) (teval E ρ sealed) (num M 1) (teval E ρ p)):=by
 unfold appendPairD3447 AppendV
 simp only [Arithmetic.dand_eval,Arithmetic.feval,pairDExact3356 A P,appendMarkerExact3447 A P,appendRangeExact3447 A P,appendHitExact3447 A P,consumedPairExact3439 A P,coeffTExact3356 A P,nOneNe A P,if_false]
 split_ifs <;> simp_all [Arithmetic.teval] <;> rfl

-- Free [q,b,n,T,row,s,ip,h0,h1,mx,k,F,c,r,a,B,sealed,out,W].
def appendFrameD3447:DFormula:=
 dand (dle (.var 7) (.var 3)) (dand (dle (.var 8) (.var 3)) (dand (bitD (.var 18) (stateT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))) (dand (bitD (.var 18) (inputT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6))) (dand (bitD (.var 18) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) .zero (.var 7))) (dand (bitD (.var 18) (headT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (coeffT3356 1) (.var 8))) (dand (bitD (.var 18) (outLenT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 17))) (.all (.imp (dle (.var 0) (.var 4)) (dand (widthPairD (.var 19) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) .zero (.var 0)) (.var 0) (.var 13)) (appendPairD3447 (.var 19) (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1) (.var 0)) (.var 10) (.var 11) (.var 12) (.var 14) (.var 15) (.var 16) (.var 17) (.var 0)))))))))))
def AppendDirectFrame(q b n T row s ip h0 h1 mx k F c r a B sealed out W:A.α):Prop:=
 leP A h0 T∧leP A h1 T∧(M).bit (sStateAt M q b n T row s) W∧(M).bit (sInputAt M q b n T row ip) W∧
 (M).bit (sHeadAt M q b n T row A.zero h0) W∧
 (M).bit (sHeadAt M q b n T row (num M 1) h1) W∧
 (M).bit (sOutLen M q b n T row out) W∧
 ∀p,leP A p T→pairAtI M W (sCellAt M q b n T row A.zero p) (widthCell A P c p)∧
 pairAtI M W (sCellAt M q b n T row (num M 1) p) (AppendV A P mx k F A.zero r a B sealed (num M 1) p)
include P in
theorem appendFrameDExact3447(ρ:A.Env):
 feval E ρ appendFrameD3447↔AppendDirectFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 18):=by
 unfold appendFrameD3447 AppendDirectFrame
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
 rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,widthPairExact A P,appendPairExact3447 A P,cellTExact A P,cellTExact A P]
 simp only [Arithmetic.teval,coeffTExact3356 A P]
 rfl

include P in
theorem directAppendFrameExact3447(q b n T row s ip h0 h1 mx k F c r a B sealed out W:A.α):
 AppendDirectFrame A P q b n T row s ip h0 h1 mx k F c r a B sealed out W↔AppendFrame A P q b n T row s ip h0 h1 mx k F c r a B sealed out W:=by
 unfold AppendDirectFrame AppendFrame SFrame
 constructor
 · rintro ⟨hh0,hh,hS,hI,h0,h1,hOut,hCells⟩
   refine ⟨⟨hS,hI,?_⟩,hOut⟩
   intro j hj
   rcases finiteTape A P j hj with rfl|rfl
   · exact ⟨by simpa [CountH] using hh0,by simpa [CountH] using h0,fun p hp=>by simpa [AppendV] using (hCells p hp).1⟩
   · have hn:=nOneNe A P
     exact ⟨by simpa [CountH,hn] using hh,by simpa [CountH,hn] using h1,fun p hp=>by simpa [AppendV,CountV,hn] using (hCells p hp).2⟩
 · rintro ⟨⟨hS,hI,hTape⟩,hOut⟩
   have h0:=hTape A.zero (numeralLt A P 0 2 (by decide))
   have h1:=hTape (num M 1) (numeralLt A P 1 2 (by decide))
   have hn:=nOneNe A P
   exact ⟨by simpa [CountH] using h0.1,by simpa [CountH,hn] using h1.1,hS,hI,
      by simpa [CountH] using h0.2.1,by simpa [CountH,hn] using h1.2.1,hOut,
      fun p hp=>⟨by simpa [AppendV] using h0.2.2 p hp,by simpa [AppendV,CountV,hn] using h1.2.2 p hp⟩⟩
include P in
theorem appendFrameExact3447(ρ:A.Env):
 feval E ρ appendFrameD3447↔AppendFrame A P (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) (ρ 5) (ρ 6) (ρ 7) (ρ 8) (ρ 9) (ρ 10) (ρ 11) (ρ 12) (ρ 13) (ρ 14) (ρ 15) (ρ 16) (ρ 17) (ρ 18):=
 (appendFrameDExact3447 A P ρ).trans (directAppendFrameExact3447 A P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
#print axioms appendRangeExact3447
#print axioms appendHitExact3447
#print axioms appendMarkerExact3447
#print axioms appendPairExact3447
#print axioms appendFrameDExact3447
#print axioms directAppendFrameExact3447
#print axioms appendFrameExact3447
end ATG.PAResearch.ROOT3447
