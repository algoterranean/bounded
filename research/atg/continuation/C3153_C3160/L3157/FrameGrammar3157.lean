import PrefixGrammar3157
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "q" => num M 66
local notation "b" => num M 7

-- Literal same physical row descriptor in the old parameter context,
-- separating actual head and carry cursor, with syntax substitutions.
-- Free [off,n,T,x,h,s,head,cursor].
def cellBaseTerm3157(n T:PATerm):PATerm:=
  .add (.add (nTerm3101 68) (.add n (nTerm3101 2))) (.mul (nTerm3101 5) (.succ T))
def widthTerm3157(n T:PATerm):PATerm:=
  .add (cellBaseTerm3157 n T) (.mul (nTerm3101 10) (.succ T))
def ctrlMap3157:TS
  | 0=>.var 0
  | 1=>.var 6
  | 2=>.var 1
  | 3=>.var 3
  | 4=>cellBaseTerm3157 (.var 1) (.var 2)
  | 5=>nTerm3101 68
  | 6=>.add (nTerm3101 68) (.add (.var 1) (nTerm3101 2))
  | 7=>.succ (.var 2)
  | 8=>.var 4
  | _=>.var 5
def tapeMap3157:TS
  | 0=>.var 0
  | 1=>.var 7
  | 2=>.var 1
  | 3=>.var 3
  | 4=>cellBaseTerm3157 (.var 1) (.var 2)
  | _=>.var 5
def frameSpecD3157:DFormula:=dor (substF ctrlMap3157 freeControlD3013) (substF tapeMap3157 tapeLocalD2965)

include P in
theorem qSizeExact3157:qSize2973 A P q=num M 68:=by
  unfold qSize2973;rw [←numAdd2973 A P]
include P in
theorem cellBaseTermExact3157(ρ:A.Env)(n T:PATerm):
    Arithmetic.teval E ρ (cellBaseTerm3157 n T)=cellBase2965 A P q (Arithmetic.teval E ρ n) (Arithmetic.teval E ρ T):=by
  unfold cellBaseTerm3157 cellBase2965
  change A.add (A.add (Arithmetic.teval E ρ (nTerm3101 68)) (A.add _ (Arithmetic.teval E ρ (nTerm3101 2)))) (A.mul (Arithmetic.teval E ρ (nTerm3101 5)) _) =_
  rw [nTermEval3101 A P,nTermEval3101 A P,nTermEval3101 A P,←numAdd2973 A P]
  rfl
include P in
theorem widthTermExact3157(ρ:A.Env)(n T:PATerm):
    Arithmetic.teval E ρ (widthTerm3157 n T)=width2965 A P q (Arithmetic.teval E ρ n) (Arithmetic.teval E ρ T):=by
  unfold widthTerm3157
  change A.add (Arithmetic.teval E ρ (cellBaseTerm3157 n T)) (A.mul (Arithmetic.teval E ρ (nTerm3101 10)) _) =_
  rw [cellBaseTermExact3157 A P,nTermEval3101 A P,widthExact2965 A P]
  rfl

def frameEnv3157(off n T x h s head cursor:A.α):A.Env:=
  Arithmetic.push off (Arithmetic.push n (Arithmetic.push T (Arithmetic.push x
    (Arithmetic.push h (Arithmetic.push s (Arithmetic.push head (fun _=>cursor)))))))
include P in
theorem frameSpecExact3157(off n T x h s head cursor:A.α):
    feval E (frameEnv3157 A off n T x h s head cursor) frameSpecD3157↔
    frameSpec3021 A P n x (cellBase2965 A P q n T) (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s head cursor off:=by
  unfold frameSpecD3157 frameSpec3021
  rw [Arithmetic.dor_eval,Arithmetic.substF_eval,Arithmetic.substF_eval]
  have hc:Arithmetic.envT E (frameEnv3157 A off n T x h s head cursor) ctrlMap3157=
      Arithmetic.push off (Arithmetic.push head (carryParams2965 A n x (cellBase2965 A P q n T)
        (controlsEnv2973 A (qSize2973 A P q) (headBase2973 A P q n) (A.succ T) h s))) :=by
    funext j;rcases j with _|_|_|_|_|_|_|_|_|j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact cellBaseTermExact3157 A P _ _ _
    · rw [qSizeExact3157 A P];exact nTermEval3101 A P _ _
    · change A.add (Arithmetic.teval E _ (nTerm3101 68)) (A.add n (Arithmetic.teval E _ (nTerm3101 2)))=headBase2973 A P q n
      rw [nTermEval3101 A P,nTermEval3101 A P]
      unfold headBase2973
      rw [qSizeExact3157 A P]
    all_goals rfl
  have ht:Arithmetic.envT E (frameEnv3157 A off n T x h s head cursor) tapeMap3157=
      Arithmetic.push off (Arithmetic.push cursor (carryParams2965 A n x (cellBase2965 A P q n T) (fun _=>s))):=by
    funext j;rcases j with _|_|_|_|_|j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact cellBaseTermExact3157 A P _ _ _
    · rfl
  rw [hc,ht]
  exact or_congr (freeControlExact3013 A P n x _ _ _ _ h s head off) (tapeLocalExact2965 A P n x _ cursor off (fun _=>s))

-- Full physical RowFrame for any internal row. Free
-- [n,T,x,W,row,h,s,head,cursor], with one bounded off binder.
def frameSpecMap3157:TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 2
  | 3=>.var 3
  | 4=>.var 6
  | 5=>.var 7
  | 6=>.var 8
  | _=>.var 9
def rowAddrTerm3157:PATerm:=
  .add (.add (nTerm3101 476) (.mul (.var 5) (widthTerm3157 (.var 1) (.var 2)))) (.var 0)
def rowFrameD3157:DFormula:=
  .all (.imp (dlt (.var 0) (widthTerm3157 (.var 1) (.var 2)))
    (iff3101 (bitD (.var 4) rowAddrTerm3157) (substF frameSpecMap3157 frameSpecD3157)))
def rowEnv3157(n T x W row h s head cursor:A.α):A.Env:=
  Arithmetic.push n (Arithmetic.push T (Arithmetic.push x (Arithmetic.push W (Arithmetic.push row
    (Arithmetic.push h (Arithmetic.push s (Arithmetic.push head (fun _=>cursor))))))))
include P in
theorem rowFrameExact3157(n T x W row h s head cursor:A.α):
    feval E (rowEnv3157 A n T x W row h s head cursor) rowFrameD3157↔
      RowFrame3021 A P q b n T x W row h s head cursor:=by
  unfold rowFrameD3157 RowFrame3021
  change (∀off,feval E (Arithmetic.push off (rowEnv3157 A n T x W row h s head cursor)) (dlt _ _)→
    feval E (Arithmetic.push off (rowEnv3157 A n T x W row h s head cursor)) (iff3101 _ _))↔_
  apply forall_congr';intro off
  rw [Arithmetic.dlt_eval E H,widthTermExact3157 A P]
  apply imp_congr Iff.rfl
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (substF _ _))∧
    (feval E _ (substF _ _)→feval E _ (bitD _ _)))↔_
  rw [bitD_internal E H Q,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (Arithmetic.push off (rowEnv3157 A n T x W row h s head cursor)) frameSpecMap3157=frameEnv3157 A off n T x h s head cursor:=by
    funext j;rcases j with _|_|_|_|_|_|_|j <;> rfl
  rw [he,frameSpecExact3157 A P]
  have ha:Arithmetic.teval E (Arithmetic.push off (rowEnv3157 A n T x W row h s head cursor)) rowAddrTerm3157=
      rowAddr2965 A (rankSize2965 A P q b) (width2965 A P q n T) row off:=by
    unfold rowAddrTerm3157
    change A.add (A.add (Arithmetic.teval E _ (nTerm3101 476)) (A.mul row (Arithmetic.teval E _ (widthTerm3157 _ _)))) off=_
    rw [nTermEval3101 A P,widthTermExact3157 A P,←rankAreaI2997 A P];rfl
  rw [ha]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

#print axioms qSizeExact3157
#print axioms cellBaseTermExact3157
#print axioms widthTermExact3157
#print axioms frameSpecExact3157
#print axioms rowFrameExact3157
end ATG.PAResearch.L2781
