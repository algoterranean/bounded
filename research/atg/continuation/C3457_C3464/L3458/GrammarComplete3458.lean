import GrammarSchedule3458
import OpenComplete3450
namespace ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem rawScheduleBudget3458(plan:ClausePlan3450 A)(n T0 T F width:A.α)
    (h:ClauseRawSchedule3450 A P plan n T0 F width)(hT:leP A T0 T):
    ClauseRawSchedule3450 A P plan n T F width:=
  ⟨h.varBound,fun k hk=>le_trans A C _ _ _ (h.paid k hk) hT,h.rowNext,h.ipNext,h.signRaw,h.firstRaw,h.strokeRaw,h.endRaw⟩

-- Closing row within paid literal horizon (including zero-literal case).
include P in
theorem lastRowBudget3458(plan:ClausePlan3450 A)(n T0 F width:A.α)
    (h:ClauseRawSchedule3450 A P plan n T0 F width)(h0:leP A (row3450 A P plan A.zero) T0):
    leP A (row3450 A P plan plan.count) T0:=by
  rcases zero_or_succ A C plan.count with hZero|⟨j,hSucc⟩
  · rw [hZero];exact h0
  · have hj:ltP A j plan.count:=by rw [hSucc];exact lt_self_succ A C _
    rw [hSucc,h.rowNext j hj];exact h.paid j hj

-- With grammar-level literal source roster, generate all paid β
-- row/input data and actual flags, then run the complete original
-- clause semantics in the model. Explicit bound uses 4L token cost,
-- plus 3 physical opening and 3 closing steps.
include P in
theorem grammarComplete3458(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (g:GrammarRoster3458 A)(F m start L w width T origin i W:A.α)
    (hRoster:GrammarRosterGood3458 A P g F m start L width)
    (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
    (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)(hClose:ClauseCloseCert3450 raw q b inside outside)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
    (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N s0) (tokenIp3458 A P start) A.zero)
    (hOpen:StdToken3442 raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2)
    (hBudget:leP A (next3_3442 A P (A.add (next3_3442 A P i) (A.mul (N 4) L))) T):
    ∃plan:ClausePlan3450 A,plan.count=g.count∧
      (∀k,ltP A k g.count→var3450 A P plan k=name3458 A P g k)∧
      ∃hit cap:Bool,
        (hit=true↔∃j,ltP A j plan.count∧litTruth3450 A P plan w j)∧
        (cap=true↔initialCap=true∨∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)∧
        EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin
          (next3_3442 A P (row3450 A P plan plan.count)) W (N (if hit then outside cap else 22))
          (if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count)))
          (if hit then A.zero else (M).one):=by
  let startRow:=next3_3442 A P i
  let T0:=A.add startRow (A.mul (N 4) L)
  let n:=A.mul (N 3) m
  have hT0:leP A T0 T:=le_trans A C _ _ _ (next3Le3442 A P _) hBudget
  have hStart:leP A startRow T0:=add_ge_left A _ _
  obtain ⟨plan,hCount,hr0,hip0,hNames,hRaw,hCloseRaw⟩:=grammarSchedule3458 A P g F m start L width startRow T0 hRoster (le_refl A C _)
  have hLast:leP A (row3450 A P plan plan.count) T0:=lastRowBudget3458 A P plan n T0 F width hRaw (hr0 ▸ hStart)
  have hPay3:leP A (next3_3442 A P (row3450 A P plan plan.count)) T:=by
    apply le_trans A C _ _ _ _ hBudget
    rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
    exact add_mono_left A C _ _ _ hLast
  have hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay3
  have hOpenTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hT0)
  obtain ⟨_,_,hOpenCode,_,_⟩:=hGrammar.2
  have hCode:GlobalRawCode M F m start (nv M 0):=by
    have hx:=hOpenCode.2
    change GlobalRawCode M F m (A.add start A.zero) _ at hx
    rw [(C).add0] at hx;exact hx
  have hOpenRaw:=rawToken3458 A P F m start 0 hCode
  have hFirstIp:ip3450 A P plan A.zero=next3_3442 A P (tokenIp3458 A P start):=hip0.trans (tokenIpNext3458 A P start)
  exact ⟨plan,hCount,hNames,openCompleteClause3450 A P raw q b s0 s1 s2 inside outside initialCap hs0 hs1 hs2 hs3 plan
    n T origin i (tokenIp3458 A P start) W F w width hTrace hMachine (rawScheduleBudget3458 A P plan n T0 T F width hRaw hT0)
    hClose hWidth hTape hBase hOpenTime hOpenRaw hOpen hr0 hFirstIp hCloseTime hCloseRaw⟩
#print axioms rawScheduleBudget3458
#print axioms lastRowBudget3458
#print axioms grammarComplete3458
end ATG.PAResearch.L3458
