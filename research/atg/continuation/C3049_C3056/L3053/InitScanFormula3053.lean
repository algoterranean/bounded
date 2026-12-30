import InitFrame3045
import InitScan3045
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Local row environment [off,row,n,B,QB,HB,stride,rank].
def initEnv3053(n B QB HB stride rank:A.α):A.Env:=
  Arithmetic.push n (Arithmetic.push B (Arithmetic.push QB (Arithmetic.push HB (Arithmetic.push stride (fun _=>rank)))))

def initialMap3053:TS
  | 0=>.var 0
  | 1=>.zero
  | 2=>.var 2
  | 3=>.zero
  | 4=>.var 3
  | 5=>.var 4
  | 6=>.var 5
  | 7=>.var 6
  | 8=>.zero
  | _=>.zero

-- Inner env [j,off,row,n,B,QB,HB,stride,rank].
def scanMap3053:TS
  | 0=>.var 1
  | 1=>.var 2
  | 2=>.var 3
  | 3=>.zero
  | 4=>.var 4
  | 5=>.var 5
  | 6=>.var 6
  | 7=>.var 7
  | 8=>.var 2
  | _=>.succ .zero

-- Input scan allocates j false work digits, no true trit bits.
-- Inner env [p,j,off,row,n,B,QB,HB,stride,rank].
def scanTapeD3053:DFormula:=
  .ex (dand (dand (dlt .zero (.var 0)) (dle (.var 0) (.var 1)))
    (.eq (.var 2) (.add (.var 5) (.add (.mul twoT (.var 0)) (.succ .zero)))))

def initScanD3053:DFormula:=
  dor (dand (.eq (.var 1) .zero) (substF initialMap3053 freeControlD3013))
    (.ex (dand (dand (.eq (.var 2) (.succ (.var 0))) (dle (.var 0) (.var 3)))
      (dor (substF scanMap3053 freeControlD3013) scanTapeD3053)))

def scanTapeSpec3053(B j off:A.α):Prop:=
  ∃p,ltP A A.zero p∧leP A p j∧off=A.add B (prependBit A p (oneA A))

include P in
theorem scanTapeExact3053(n B QB HB stride rank row j off:A.α):
    feval E (Arithmetic.push j (Arithmetic.push off (Arithmetic.push row (initEnv3053 A n B QB HB stride rank)))) scanTapeD3053↔
    scanTapeSpec3053 A B j off:=by
  unfold scanTapeD3053 scanTapeSpec3053
  change (∃p,feval E (Arithmetic.push p (Arithmetic.push j (Arithmetic.push off (Arithmetic.push row
    (initEnv3053 A n B QB HB stride rank))))) (dand _ _))↔_
  apply exists_congr
  intro p
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H]
  change ((ltP A A.zero p∧leP A p j)∧off=A.add B (prependBit A p (oneA A)))↔_
  simp only [and_assoc]

include P in
theorem initScanExact3053(n B QB HB stride rank row off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push row (initEnv3053 A n B QB HB stride rank))) initScanD3053↔
    (row=A.zero∧ltP A off B∧freeCtlSpec3013 A P QB HB stride A.zero A.zero A.zero off)∨
    (∃j,row=A.succ j∧leP A j n∧
      ((ltP A off B∧freeCtlSpec3013 A P QB HB stride row (oneA A) row off)∨scanTapeSpec3053 A B j off)):=by
  let ξ:=Arithmetic.push off (Arithmetic.push row (initEnv3053 A n B QB HB stride rank))
  have hi:Arithmetic.envT E ξ initialMap3053=
    Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n A.zero B
      (controlsEnv2973 A QB HB stride A.zero A.zero))):=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  change feval E ξ initScanD3053↔_
  unfold initScanD3053
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.substF_eval,hi]
  apply or_congr
  · exact and_congr Iff.rfl (freeControlExact3013 A P n A.zero B QB HB stride A.zero A.zero A.zero off)
  · apply exists_congr
    intro j
    rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dle_eval E H,Arithmetic.dor_eval,Arithmetic.substF_eval]
    have hm:Arithmetic.envT E (Arithmetic.push j ξ) scanMap3053=
      Arithmetic.push off (Arithmetic.push row (carryParams2965 A n A.zero B
        (controlsEnv2973 A QB HB stride row (oneA A)))):=by
      funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
    rw [hm]
    exact (and_congr Iff.rfl (or_congr
      (freeControlExact3013 A P n A.zero B QB HB stride row (oneA A) row off)
      (scanTapeExact3053 A P n B QB HB stride rank row j off))).trans and_assoc

-- Rank header in environment [address,n,B,QB,HB,stride,rank].
def scanRankD3053:DFormula:=bitD (.var 6) (.var 0)
include P in
theorem scanRankExact3053(a n B QB HB stride rank:A.α):
    feval E (Arithmetic.push a (initEnv3053 A n B QB HB stride rank)) scanRankD3053↔(M).bit a rank:=by
  unfold scanRankD3053
  rw [bitD_internal E H Q]
  rfl

#print axioms scanTapeExact3053
#print axioms initScanExact3053
#print axioms scanRankExact3053
end ATG.PAResearch.L2781
