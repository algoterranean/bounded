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
-- control head is the subtraction witness satisfying k+head=cut.
def rewCtrlMap3037:TS
 | 0=>.var 1
 | 1=>.var 0
 | 2=>.var 3
 | 3=>.var 4
 | 4=>.var 5
 | 5=>.var 6
 | 6=>.var 7
 | 7=>.var 8
 | 8=>.var 9
 | _=>.var 10

def rewTapeMap3037:TS
 | 0=>.var 1
 | 1=>.zero
 | 2=>.var 3
 | 3=>.var 4
 | 4=>.var 5
 | _=>.var 10

-- Rewinding state2 before and including origin; state3 after origin.
-- Tail frame is set by the existing piece environment.
def rewD3037:DFormula:=
  dor (.ex (dand (.eq (.add (.var 2) (.var 0)) (.var 12))
      (dor (substF rewCtrlMap3037 freeControlD3013) (substF rewTapeMap3037 tapeLocalD2965))))
    (dand (dlt (.var 11) (.var 1))
      (dor (substF tailCtrlMap3021 freeControlD3013) (substF tailTapeMap3021 tapeLocalD2965)))

include P in
theorem rewEval3037(n x B QB HB stride h s rank cut y c2 p2 s2 k off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push k (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2))) rewD3037↔
      (∃p,A.add k p=cut∧frameSpec3021 A P n x B QB HB stride h s p A.zero off)∨
      (ltP A cut k∧frameSpec3021 A P n y B QB HB stride h s2 p2 c2 off):=by
  let ξ:=Arithmetic.push off (Arithmetic.push k (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2))
  have ht:Arithmetic.envT E ξ tailCtrlMap3021=
      Arithmetic.push off (Arithmetic.push p2 (carryParams2965 A n y B (controlsEnv2973 A QB HB stride h s2))):=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  have htape:Arithmetic.envT E ξ tailTapeMap3021=
      Arithmetic.push off (Arithmetic.push c2 (carryParams2965 A n y B (fun _=>s2))):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  change feval E ξ rewD3037↔_
  unfold rewD3037
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,ht,htape]
  apply or_congr
  · apply exists_congr
    intro p
    rw [Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.substF_eval,Arithmetic.substF_eval]
    have hr:Arithmetic.envT E (Arithmetic.push p ξ) rewCtrlMap3037=
        Arithmetic.push off (Arithmetic.push p (carryParams2965 A n x B (controlsEnv2973 A QB HB stride h s))):=by
      funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
    have hp:Arithmetic.envT E (Arithmetic.push p ξ) rewTapeMap3037=
        Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n x B (fun _=>s))):=by
      funext i;rcases i with _|_|_|_|_|i <;> rfl
    rw [hr,hp]
    exact and_congr Iff.rfl (or_congr
      (freeControlExact3013 A P n x B QB HB stride h s p off)
      (tapeLocalExact2965 A P n x B A.zero off (fun _=>s)))
  · exact and_congr Iff.rfl (or_congr
      (freeControlExact3013 A P n y B QB HB stride h s2 p2 off)
      (tapeLocalExact2965 A P n y B c2 off (fun _=>s2)))

#print axioms rewEval3037
end ATG.PAResearch.L2781
