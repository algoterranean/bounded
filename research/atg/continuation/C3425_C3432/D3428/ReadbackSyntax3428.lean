import ReadPayload3428
import Payload3205
namespace ATG.PAResearch.D3428
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.Z3379 ATG.PAResearch.D3420
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "G" => actualWordGraphs E H (expanded_beta A C) (expanded_induction A C) Q (expanded_length_laws A C)

def sLenT3428(q b n T i j:PATerm):PATerm:=
  .add (sRowT q b n T i) (.add (sOutT q n T) j)
include P in
theorem sLenT_exact3428(ρ:A.Env)(q b n T i j:PATerm):
    teval E ρ (sLenT3428 q b n T i j)=sOutLen M (teval E ρ q) (teval E ρ b)
      (teval E ρ n) (teval E ρ T) (teval E ρ i) (teval E ρ j):=by
  simp only [sLenT3428,sRowT,sSizeT,sOutT,sCellT,sHeadT,Arithmetic.teval,nTermEval3101 A P]
  unfold sOutLen sRowBase sRowSize sOutBase sCellBase sHeadBase sc
  rw [show num M 1=(M).one from zero_add A C _]
  rfl

-- Calling convention [q,b,n,T,e,W,F,l,v], read the actual terminal row T.
def receiptEnv3428(q b n T e W F l v:A.α):A.Env
  | 0=>q | 1=>b | 2=>n | 3=>T | 4=>e | 5=>W | 6=>F | 7=>l | _=>v
def terminalPayloadBitsD3428:DFormula:=
  .all (.imp (dlt (.var 0) (.var 8))
    (payloadIffD (bitD (.var 9) (.var 0))
      (bitD (.var 6) (sBitT (.var 1) (.var 2) (.var 3) (.var 4) (.var 4) (.var 0)))))
def terminalReadbackD3428:DFormula:=
  dand (dle (.var 7) (.var 3))
    (dand (bitD (.var 5) (sLenT3428 (.var 0) (.var 1) (.var 2) (.var 3) (.var 3) (.var 7)))
      (dand (lenD (.var 8) (.succ (.var 7)))
        (dand (bitD (.var 8) (.var 7)) terminalPayloadBitsD3428)))
include P in
theorem terminalPayloadBitsExact3428(q b n T e W F l v:A.α):
    feval E (receiptEnv3428 A q b n T e W F l v) terminalPayloadBitsD3428↔
      ∀j,ltP A j l→((M).bit j v↔(M).bit (sOutBit M q b n T T j) W):=by
  unfold terminalPayloadBitsD3428
  change (∀j,feval E (Arithmetic.push j (receiptEnv3428 A q b n T e W F l v)) (dlt _ _)→
      feval E _ (payloadIffD _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H]
  apply imp_congr Iff.rfl
  unfold payloadIffD
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧
    (feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
  rw [bitD_internal E H Q,bitD_internal E H Q,sBitT_exact A P]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include P in
theorem terminalReadbackExact3428(q b n T e W F l v:A.α):
    feval E (receiptEnv3428 A q b n T e W F l v) terminalReadbackD3428↔
      SearchReadback3428 A P q b n T T W l v:=by
  unfold terminalReadbackD3428
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,
    Arithmetic.dle_eval E H,bitD_internal E H Q,sLenT_exact3428 A P,lenD_graph E H Q G,
    bitD_internal E H Q,terminalPayloadBitsExact3428 A P]
  change (leP A l T∧(M).bit (sOutLen M q b n T T l) W∧A.succ l=(M).length v∧
    (M).bit l v∧∀j,ltP A j l→((M).bit j v↔(M).bit (sOutBit M q b n T T j) W))↔_
  constructor
  · rintro ⟨hl,hh,he,hm,hb⟩
    exact ⟨hl,hh,he.symm,hm,hb⟩
  · intro h
    exact ⟨h.bounded,h.hot,h.len.symm,h.marker,h.bits⟩

def receiptNumMap3428:TS
  | 0 => .var 0 | 1 => .var 1 | 2 => .var 2 | 3 => .var 3 | _ => .zero
def receiptStrMap3428:TS
  | 0 => .var 4 | 1 => .var 5 | _ => .var 6
def firstSearchCheckD3428(sign:Bool):DFormula:=
  trueChecker3157 (firstSearchRecord3420 sign) receiptNumMap3428 receiptStrMap3428
include P in
theorem firstSearchCheckExact3428(q b n T e W F l v:A.α)(sign:Bool):
    feval E (receiptEnv3428 A q b n T e W F l v) (firstSearchCheckD3428 sign)↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 sign):=by
  unfold firstSearchCheckD3428
  rw [trueCheckerExact3157 A P]
  have hn:Arithmetic.envT E (receiptEnv3428 A q b n T e W F l v) receiptNumMap3428=stepEnvI M q b n T A.zero A.zero:=by
    funext j;rcases j with _|_|_|_|_|j<;>rfl
  have hs:Arithmetic.envT E (receiptEnv3428 A q b n T e W F l v) receiptStrMap3428=stringsI M e W F:=by
    funext j;rcases j with _|_|j<;>rfl
  rw [hn,hs]

def receiptValMap3428:TS
  | 0=>.succ .zero | 1=>.var 6 | _=>.var 8
def receiptValD3428:DFormula:=substF receiptValMap3428 rawCheckD
include P in
theorem receiptValExact3428(q b n T e W F l v:A.α):
    feval E (receiptEnv3428 A q b n T e W F l v) receiptValD3428↔
      Check A P rawCheckD (rawEnv A F v):=by
  unfold receiptValD3428 Check
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (receiptEnv3428 A q b n T e W F l v) receiptValMap3428=Arithmetic.push (oneA A) (rawEnv A F v):=by
    funext j;rcases j with _|_|j<;>rfl
  rw [he]
  rfl

-- Normal signed record: actual positive first terminal AND complete
-- physical output AND independent original raw Val. It is NOT enough
-- for arbitrary code simply to terminate with the YES state.
def positiveSearchReceiptD3428:DFormula:=
  dand (firstSearchCheckD3428 true) (dand terminalReadbackD3428 receiptValD3428)
include P in
theorem positiveSearchReceiptExact3428(q b n T e W F l v:A.α):
    feval E (receiptEnv3428 A q b n T e W F l v) positiveSearchReceiptD3428↔
      Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 true)∧
      SearchReadback3428 A P q b n T T W l v∧Check A P rawCheckD (rawEnv A F v):=by
  unfold positiveSearchReceiptD3428
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,firstSearchCheckExact3428 A P,terminalReadbackExact3428 A P,receiptValExact3428 A P]

#print axioms sLenT_exact3428
#print axioms terminalPayloadBitsExact3428
#print axioms terminalReadbackExact3428
#print axioms firstSearchCheckExact3428
#print axioms receiptValExact3428
#print axioms positiveSearchReceiptExact3428
end ATG.PAResearch.D3428
