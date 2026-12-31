import FrameSyntax3409
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

noncomputable def tokenPos(k:A.α):A.α:=A.succ (A.mul k (num M 3))
def tokenBudget(m:A.α):A.α:=A.succ (A.succ (A.succ (A.succ m)))
def paidRow(k B:A.α):A.α:=A.succ (A.mul k B)

def TokenCore(k B q b n T W:A.α):Prop:=
  ∃t run mx,leP A t (paidRow A k B)∧leP A run mx∧leP A mx k∧
    WidthFrame A P q b n T t (num M 1) (tokenPos A P k) (A.succ run) mx W

-- Free [k,m,B,q,b,n,T,W], pay actual elapsed and store existential
-- t,run,max. After three existential binders: [mx,run,t,k,m,B,q,b,n,T,W].
def tokenMap : TS:=fun j=>match j with
  | 0=>.var 6|1=>.var 7|2=>.var 8|3=>.var 9|4=>.var 2
  | 5=>coeffT3356 1|6=>.succ (.mul (.var 3) (coeffT3356 3))
  | 7=>.succ (.var 1)|8=>.var 0|_=>.var 10

def tokenCoreD:DFormula:=.ex (.ex (.ex
  (dand (dle (.var 2) (.succ (.mul (.var 3) (.var 5))))
  (dand (dle (.var 1) (.var 0)) (dand (dle (.var 0) (.var 3)) (substF tokenMap frameD))))))
def tokenD:DFormula:=.imp (dle (.var 0) (.var 1)) tokenCoreD

def tokenEnv(m B q b n T W:A.α):A.Env:=fun j=>match j with
  | 0=>m|1=>B|2=>q|3=>b|4=>n|5=>T|_=>W

include P in
theorem tokenExact(k m B q b n T W:A.α):
    feval E (Arithmetic.push k (tokenEnv A m B q b n T W)) tokenD↔
      (leP A k m→TokenCore A P k B q b n T W):=by
  unfold tokenD TokenCore
  change (feval E _ (dle _ _)→feval E _ tokenCoreD)↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  unfold tokenCoreD
  change (∃t run mx,feval E (Arithmetic.push mx (Arithmetic.push run (Arithmetic.push t (Arithmetic.push k (tokenEnv A m B q b n T W))))) (dand _ _))↔_
  apply exists_congr;intro t
  apply exists_congr;intro run
  apply exists_congr;intro mx
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H,Arithmetic.substF_eval,frameDExact,directFrameExact]
  simp only [tokenMap,Arithmetic.envT,Arithmetic.teval,coeffTExact3356 A P,paidRow,tokenPos]
  rfl

#print axioms tokenExact
end ATG.PAResearch.A3417
