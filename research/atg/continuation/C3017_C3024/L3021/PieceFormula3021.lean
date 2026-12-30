import FreeHead3013
import FinishStep3013
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Semantic rule for an individual historical physical row, where
-- numerical tape cursor and physical head are independent.
def frameSpec3021(n x B QB HB stride h s head cursor off:A.α):Prop:=
  (ltP A off B∧freeCtlSpec3013 A P QB HB stride h s head off)∨
  ∃u,off=A.add B u∧tapeBitSpec2949 A P x n cursor u

-- Shared parameter vector [n,x,B,QB,HB,stride,h,s,rank,cut,y,cursor2,head2,s2].
def pieceEnv3021(n x B QB HB stride h s rank cut y cursor2 head2 s2:A.α):A.Env:=
  Arithmetic.push n (Arithmetic.push x (Arithmetic.push B
  (Arithmetic.push QB (Arithmetic.push HB (Arithmetic.push stride
  (Arithmetic.push h (Arithmetic.push s (Arithmetic.push rank (Arithmetic.push cut
  (Arithmetic.push y (Arithmetic.push cursor2 (Arithmetic.push head2 (fun _=>s2)))))))))))))

def prefixCtrlMap3021:TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 2
  | 3=>.var 3
  | 4=>.var 4
  | 5=>.var 5
  | 6=>.var 6
  | 7=>.var 7
  | 8=>.var 8
  | _=>.var 9

def tailCtrlMap3021:TS
  | 0=>.var 0
  | 1=>.var 14
  | 2=>.var 2
  | 3=>.var 12
  | 4=>.var 4
  | 5=>.var 5
  | 6=>.var 6
  | 7=>.var 7
  | 8=>.var 8
  | _=>.var 15

def tailTapeMap3021:TS
  | 0=>.var 0
  | 1=>.var 13
  | 2=>.var 2
  | 3=>.var 12
  | 4=>.var 4
  | _=>.var 15

-- A genuine literal disjunction of two row formulas with internal cut.
def pieceD3021:DFormula:=
  dor (dand (dle (.var 1) (.var 11))
    (dor (substF prefixCtrlMap3021 controlD2973) tapeLocalD2965))
    (dand (dlt (.var 11) (.var 1))
      (dor (substF tailCtrlMap3021 freeControlD3013) (substF tailTapeMap3021 tapeLocalD2965)))

include P in
theorem pieceEval3021(n x B QB HB stride h s rank cut y c2 p2 s2 k off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push k (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2))) pieceD3021↔
      (leP A k cut∧frameSpec3021 A P n x B QB HB stride h s (A.succ k) k off)∨
      (ltP A cut k∧frameSpec3021 A P n y B QB HB stride h s2 p2 c2 off):=by
  let ξ:=Arithmetic.push off (Arithmetic.push k (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2))
  have hpre:Arithmetic.envT E ξ prefixCtrlMap3021=
      Arithmetic.push off (Arithmetic.push k (carryParams2965 A n x B (controlsEnv2973 A QB HB stride h s))):=by
    funext i
    rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  have ht:Arithmetic.envT E ξ tailCtrlMap3021=
      Arithmetic.push off (Arithmetic.push p2 (carryParams2965 A n y B (controlsEnv2973 A QB HB stride h s2))):=by
    funext i
    rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  have htape:Arithmetic.envT E ξ tailTapeMap3021=
      Arithmetic.push off (Arithmetic.push c2 (carryParams2965 A n y B (fun _=>s2))):=by
    funext i
    rcases i with _|_|_|_|_|i <;> rfl
  change feval E ξ pieceD3021↔_
  unfold pieceD3021
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
      Arithmetic.dle_eval E H,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,Arithmetic.dor_eval,
      Arithmetic.substF_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,hpre,ht,htape]
  have hx:feval E ξ tapeLocalD2965↔∃u,off=A.add B u∧tapeBitSpec2949 A P x n k u:=
    tapeLocalExact2965 A P n x B k off _
  exact or_congr (and_congr Iff.rfl (or_congr
    (controlExact2973 A P n x B QB HB stride h s k off) hx))
    (and_congr Iff.rfl (or_congr
      (freeControlExact3013 A P n y B QB HB stride h s2 p2 off)
      (tapeLocalExact2965 A P n y B c2 off (fun _=>s2))))

include P in
theorem pieceRankHeader3021(a start n x B QB HB stride h s rank cut y c2 p2 s2:A.α):
    feval E (Arithmetic.push a (Arithmetic.push start (pieceEnv3021 A n x B QB HB stride h s rank cut y c2 p2 s2)))
      rankHeader2997↔(M).bit a rank:=by
  unfold rankHeader2997
  rw [bitD_internal E H Q]
  rfl

#print axioms pieceEval3021
#print axioms pieceRankHeader3021
end ATG.PAResearch.L2781
