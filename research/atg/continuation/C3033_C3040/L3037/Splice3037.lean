import RewindGrid3037
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
open Arithmetic (feval)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Actual internal word splicing at a numerical bit boundary. Input
-- words may have nonstandard lengths, no host concatenation.
def bitSpliceD3037:DFormula:=
  dor (dand (dlt (.var 0) (.var 1)) (bitD (.var 2) (.var 0)))
    (dand (dle (.var 1) (.var 0)) (bitD (.var 3) (.var 0)))

include P in
theorem bitSplice3037(cut W0 W1 N:A.α):
    ∃W,(M).length W=A.succ N∧
      ∀j,ltP A j N→
        ((M).bit j W↔(ltP A j cut∧(M).bit j W0)∨(leP A cut j∧(M).bit j W1)):=by
  let ρ:=Arithmetic.push cut (Arithmetic.push W0 (fun _=>W1))
  obtain ⟨W,hlen,hbits,_⟩:=actual_marked_comprehension A P bitSpliceD3037 N ρ
  refine ⟨W,hlen,?_⟩
  intro j hj
  rw [hbits j hj]
  unfold bitSpliceD3037
  rw [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
    Arithmetic.dlt_eval E H,Arithmetic.dle_eval E H,bitD_internal E H Q,bitD_internal E H Q]
  rfl

#print axioms bitSplice3037
end ATG.PAResearch.L2781
