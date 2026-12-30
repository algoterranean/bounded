import PieceFormula3021
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- In inner environment [head,off,k,n,x,B,QB,HB,stride,h,s,rank,cut,...],
-- input head is subtraction witness satisfying k+head=cut, work head zero.
def resetCtrlMap3061:TS
 | 0=>.var 1
 | 1=>.zero
 | 2=>.var 3
 | 3=>.var 4
 | 4=>.var 5
 | 5=>.var 6
 | 6=>.var 7
 | 7=>.var 8
 | 8=>.var 0
 | _=>.var 10

def resetTapeMap3061:TS
 | 0=>.var 1
 | 1=>.zero
 | 2=>.var 3
 | 3=>.var 4
 | 4=>.var 5
 | _=>.var 10

-- Resetting state3 before and including input origin; parser base after origin.
-- Tail frame is set by the existing piece environment.
def resetD3061:DFormula:=
  dor (.ex (dand (.eq (.add (.var 2) (.var 0)) (.var 12))
      (dor (substF resetCtrlMap3061 freeControlD3013) (substF resetTapeMap3061 tapeLocalD2965))))
    (dand (dlt (.var 11) (.var 1))
      (dor (substF tailCtrlMap3021 freeControlD3013) (substF tailTapeMap3021 tapeLocalD2965)))

include P in
theorem resetEval3061(n x B QB HB stride h s rank cut y c2 p2 s2 k off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push k (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2))) resetD3061↔
      (∃p,A.add k p=cut∧frameSpec3021 A P n x B QB HB stride p s A.zero A.zero off)∨
      (ltP A cut k∧frameSpec3021 A P n y B QB HB stride h s2 p2 c2 off):=by
  let ξ:=Arithmetic.push off (Arithmetic.push k (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2))
  have ht:Arithmetic.envT E ξ tailCtrlMap3021=
      Arithmetic.push off (Arithmetic.push p2 (carryParams2965 A n y B (controlsEnv2973 A QB HB stride h s2))):=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  have htape:Arithmetic.envT E ξ tailTapeMap3021=
      Arithmetic.push off (Arithmetic.push c2 (carryParams2965 A n y B (fun _=>s2))):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  change feval E ξ resetD3061↔_
  unfold resetD3061
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,ht,htape]
  apply or_congr
  · apply exists_congr
    intro p
    rw [Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.substF_eval,Arithmetic.substF_eval]
    have hr:Arithmetic.envT E (Arithmetic.push p ξ) resetCtrlMap3061=
        Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n x B (controlsEnv2973 A QB HB stride p s))):=by
      funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
    have hp:Arithmetic.envT E (Arithmetic.push p ξ) resetTapeMap3061=
        Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n x B (fun _=>s))):=by
      funext i;rcases i with _|_|_|_|_|i <;> rfl
    rw [hr,hp]
    exact and_congr Iff.rfl (or_congr
      (freeControlExact3013 A P n x B QB HB stride p s A.zero off)
      (tapeLocalExact2965 A P n x B A.zero off (fun _=>s)))
  · exact and_congr Iff.rfl (or_congr
      (freeControlExact3013 A P n y B QB HB stride h s2 p2 off)
      (tapeLocalExact2965 A P n y B c2 off (fun _=>s2)))

#print axioms resetEval3061
end ATG.PAResearch.L2781
