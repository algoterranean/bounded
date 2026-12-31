import WritePair3492
namespace ATG.PAResearch.D3492
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.A3369
open ATG.TwoSorted
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 8000000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C

-- Both actual source-write digits execute at adjacent real physical
-- grid cells. The only changed cells are these two. The source row's
-- trit is read exactly from original static action field, twice.
include P in
theorem actualWritePair3492(rid time p:A.α)(track w0 w1 z:Nat)(V:A.α→A.α→A.α)
    (hrid:ltP A rid (A.mul (num M 972) D.q))(hj:track<5)(hw0:w0<3)(hw1:w1<3)(hz:z<3)
    (hPaid:leP A (A.succ (A.succ time)) D.T)
    (hAction:pairAtI M D.E (actionAtI M D.q D.b rid (num M track)) (num M z))
    (hf:writeFrame3492 A P D rid time 18 track p V)
    (hW0:V (num M 0) p=num M w0)(hW1:V (num M 0) (A.succ p)=num M w1)(hV:V (num M 1) D.h=num M D.v):
    writeFrame3492 A P D rid (sc M (sc M time)) 20 track (A.succ (A.succ p))
      (patchScratch3468 A (patchScratch3468 A V p (num M (z/2))) (A.succ p) (num M (z%2))):=by
  have hts:ltP A (A.succ time) D.T:=(succ_le_lt A C _ _).mp hPaid
  have ht:ltP A time D.T:=lt_trans A C _ _ _ (lt_self_succ A C time) hts
  have h1:=actualWriteDigit3492 A P D rid time p false track w0 z V hrid hj hw0 hz ht hAction hf hW0 hV
  let U:=patchScratch3468 A V p (num M (z/2))
  have hn:A.succ p≠p:=by intro he;have hh:=lt_self_succ A C p;rw [he] at hh;exact lt_irrefl A C _ hh
  have hw':U (num M 0) (A.succ p)=num M w1:=by
    simp [U,patchScratch3468,show num M 0=A.zero by rfl,hn] <;> exact hW1
  have hne:num M 1≠A.zero:=by intro he;have hh:1=0:=numInj2981 A P he;omega
  have hv':U (num M 1) D.h=num M D.v:=by simpa [U,patchScratch3468,hne] using hV
  have hts':ltP A (sc M time) D.T:=by rw [scEq3005 A P];exact hts
  exact actualWriteDigit3492 A P D rid (sc M time) (A.succ p) true track w1 z U hrid hj hw1 hz hts' hAction h1 hw' hv'
#print axioms actualWritePair3492
end ATG.PAResearch.D3492
