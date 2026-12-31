import StrokeMacro3457
import AppendSyntax3447
namespace ATG.PAResearch.A3457
open ATG.PAResearch.A3441
open ATG.PAResearch.A3433
open ATG.PAResearch.A3425
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3463
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C













noncomputable def strokeOffset(j:A.α):A.α:=A.add (num M 6) (A.mul j (num M 3))
noncomputable def strokeRow(start j:A.α):A.α:=A.add start (A.mul j (num M 4))
def offsetT(j:PATerm):PATerm:=.add (coeffT3356 6) (.mul j (coeffT3356 3))
-- Free [j,q,b,n,T,start,mx,K,U,c,B,out,W].
def strokeMap:TS:=fun i=>match i with
 |0=>.var 1|1=>.var 2|2=>.var 3|3=>.var 4|4=>.add (.var 5) (.mul (.var 0) (coeffT3356 4))
 |5=>coeffT3356 19|6=>.succ (.var 3)|7=>.succ (.var 0)
 |8=>.add (.add (.succ (.succ (.var 6))) (.var 7)) (offsetT (.var 0))
 |9=>.var 6|10=>.var 7|11=>.var 8|12=>.var 9|13=>.var 9|14=>offsetT (.var 0)|15=>.var 10
 |16=>.zero|17=>.var 11|_=>.var 12
def strokeD:DFormula:=.imp (dle (.var 0) (.var 9)) (substF strokeMap appendFrameD3447)
def strokeEnv(q b n T start mx K U c B out W:A.α):A.Env:=fun j=>match j with
 |0=>q|1=>b|2=>n|3=>T|4=>start|5=>mx|6=>K|7=>U|8=>c|9=>B|10=>out|_=>W
def StrokeCore(j q b n T start mx K U c B out W:A.α):Prop:=
 AppendFrame A P q b n T (strokeRow A P start j) (num M 19) (A.succ n) (A.succ j) (A.add (appendBase3447 A mx K) (strokeOffset A P j)) mx K U c c (strokeOffset A P j) B A.zero out W
include P in
theorem strokeExact(j q b n T start mx K U c B out W:A.α):
 feval E (Arithmetic.push j (strokeEnv A q b n T start mx K U c B out W)) strokeD↔
 (leP A j c→StrokeCore A P j q b n T start mx K U c B out W):=by
 unfold strokeD StrokeCore
 change (feval E _ (dle _ _)→feval E _ (substF _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval,appendFrameExact3447]
 simp only [strokeMap,offsetT,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,strokeRow,strokeOffset,appendBase3447,queryBase3431]
 rfl

include P in
theorem strokeOffsetNext(j:A.α):strokeOffset A P (A.succ j)=A.succ (A.succ (A.succ (strokeOffset A P j))):=by
 unfold strokeOffset;rw [succ_mul A C]
 have h3:num M 3=A.succ (A.succ (A.succ A.zero)):=by rw [numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
 rw [h3];simp only [(C).addS,(C).add0]
include P in
theorem strokeRowNext(start j:A.α):strokeRow A P start (A.succ j)=sc M (sc M (sc M (sc M (strokeRow A P start j)))):=by
 unfold strokeRow;rw [succ_mul A C]
 have h4:num M 4=A.succ (A.succ (A.succ (A.succ A.zero))):=by rw [numSucc2973 A P 3,numSucc2973 A P 2,numSucc2973 A P 1,numSucc2973 A P 0];rfl
 rw [h4];simp only [(C).addS,(C).add0,scEq3005 A P]
include P in
theorem strokeRowMono(start j c:A.α)(hj:leP A j c):leP A (strokeRow A P start j) (strokeRow A P start c):=by
 unfold strokeRow
 apply add_mono_left A C
 rw [mul_comm A C j _,mul_comm A C c _]
 exact mul_mono_left A C _ _ _ hj

include P in
theorem strokeAll(ρ:A.Env)(q b n T start e W F mx K U c B out:A.α)
 (ctx:WidthCtx A P ρ q b n T e W F)(hc:leP A c mx)(hout:leP A out T)(hEnd:leP A (strokeRow A P start c) T)
 (hBits:∀j,ltP A j c→(M).bit (strokeOffset A P j) B∧¬(M).bit (A.succ (strokeOffset A P j)) B∧¬(M).bit (A.succ (A.succ (strokeOffset A P j))) B)
 (hf:AppendFrame A P q b n T start (num M 19) (A.succ n) (A.succ A.zero) (A.add (appendBase3447 A mx K) (num M 6)) mx K U c c (num M 6) B A.zero out W):
 ∀j,leP A j c→StrokeCore A P j q b n T start mx K U c B out W:=by
 let η:=strokeEnv A q b n T start mx K U c B out W
 have hb:feval E (Arithmetic.push A.zero η) strokeD:=by
   apply (strokeExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro _
   unfold StrokeCore strokeRow strokeOffset
   rw [zero_mul A C,zero_mul A C,(C).add0,(C).add0];exact hf
 have hs(j:A.α)(hprev:feval E (Arithmetic.push j η) strokeD):feval E (Arithmetic.push (A.succ j) η) strokeD:=by
   apply (strokeExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr;intro hj
   have hlt:ltP A j c:=(succ_le_lt A C _ _).mp hj
   have hpay:=le_trans A C _ _ _ (strokeRowMono A P start (A.succ j) c hj) hEnd
   rw [strokeRowNext A P,scEq3005 A P] at hpay
   have ht:ltP A (sc M (sc M (sc M (strokeRow A P start j)))) T:=(succ_le_lt A C _ _).mp hpay
   obtain ⟨h0,h1,h2⟩:=hBits j hlt
   have ha:ltP A A.zero (strokeOffset A P j):=lt_le_trans A C _ _ _ (numeralLt A P 0 6 (by decide)) (add_ge_left A _ _)
   have hh:=variableStrokeMacro A P ρ q b n T (strokeRow A P start j) e W F mx K U c j (strokeOffset A P j) B out ctx ht hc hout hlt ha h0 h1 h2
    ((strokeExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
   unfold StrokeCore;rw [strokeRowNext A P,strokeOffsetNext A P];exact hh
 intro j hj
 exact (strokeExact A P _ _ _ _ _ _ _ _ _ _ _ _ _).mp (expanded_induction A C strokeD η hb hs j) hj
#print axioms strokeExact
#print axioms strokeOffsetNext
#print axioms strokeRowNext
#print axioms strokeRowMono
#print axioms strokeAll
end ATG.PAResearch.A3457
