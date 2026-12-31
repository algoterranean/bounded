import QExists3221
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3205
open ATG.TwoSorted PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.NativeSATCode
open Arithmetic (feval push)
set_option maxHeartbeats 1200000
attribute [local irreducible] typedQD3213
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "B" => expanded_beta A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C
local notation "codeW" => embedWord2973 A nativeWord

-- Exact original typed finite-window claim (unrestricted code, reserved solver witness).
-- free [w,F,u,d,N,e], legal input & in-window physical length.
def legalN3213:TS:=fun i=>if i=0 then .succ .zero else .var 1
def legalInputD3213:DFormula:=dand
  (substF legalN3213 (checkerGraph rawValidCNFFormula (fun _=>.zero) (fun _=>.var 0)))
  (substF legalN3213 markCheckD)
def stageEnv3213(w F u d N e:A.α):A.Env
  | 0=>w | 1=>F | 2=>u | 3=>d | 4=>N | _=>e
def windowQMap3213:TS
  | 0=>.var 0 | 1=>.var 2 | 2=>.var 3 | 3=>.var 1 | _=>.var 5
def lengthGuard3213:DFormula:=
  .ex (dand (lenD (.var 2) (.var 0)) (dle (.var 0) (.var 5)))
def stageBody3213:DFormula:=
  .imp (dand legalInputD3213 lengthGuard3213) (substF windowQMap3213 typedQD3213)
include P in
theorem stageBodyExact3213(w F u d N e:A.α):
    feval E (stageEnv3213 A w F u d N e) stageBody3213↔
    (legal2933 A P F∧leP A ((M).length F) N→PhysicalQ2941 A P e F d u w):=by
  unfold stageBody3213
  change (feval E _ (dand legalInputD3213 lengthGuard3213)→
    feval E _ (substF windowQMap3213 typedQD3213))↔_
  rw [Arithmetic.dand_eval,Arithmetic.substF_eval]
  have hq:Arithmetic.envT E (stageEnv3213 A w F u d N e) windowQMap3213=
      qEnv3213 A w u d F e:=by funext i;rcases i with _|_|_|_|i<;>rfl
  rw [hq,typedQExact3213 A P e F d u w]
  apply imp_congr_left
  apply and_congr
  · unfold legalInputD3213
    rw [Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.substF_eval]
    have he:Arithmetic.envT E (stageEnv3213 A w F u d N e) legalN3213=
        Arithmetic.push (oneA A) (fun _=>F):=by funext i;cases i<;>rfl
    rw [he]
    change (Check A P (checkerGraph rawValidCNFFormula (fun _=>.zero) (fun _=>.var 0)) (fun _=>F) ∧
      Check A P markCheckD (fun _=>F))↔legal2933 A P F
    unfold legal2933
    apply and_congr _ Iff.rfl
    unfold Check
    rw [checker_graph_eval A P]
    change BoolRel A (oneA A) (Eval M (fun _=>A.zero) (fun _=>F) rawValidCNFFormula)↔_
    exact ⟨fun h=>(boolRel_one A P _ _ h).mp rfl,fun h=>Or.inl ⟨h,rfl⟩⟩
  · change (∃k,feval E (Arithmetic.push k (stageEnv3213 A w F u d N e)) (dand _ _))↔_
    simp only [Arithmetic.dand_eval,lenD_graph E H Q (actualWordGraphs E H B I Q L),Arithmetic.dle_eval E H]
    change (∃k,k=(M).length F∧leP A k N)↔_
    exact ⟨fun ⟨k,h,hk⟩=>h ▸ hk,fun h=>⟨_,rfl,h⟩⟩

#print axioms stageBodyExact3213
end ATG.PAResearch.L3213
