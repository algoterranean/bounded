import RunClauseClose3537
import LiteralCoverage3474
import OuterOwner3474
namespace ATG.PAResearch.A3537
open ATG.PAResearch.L3474 ATG.PAResearch.L3458 ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem actualClause3537(raw:List Bool)(q b s0 s1 s2:Nat)(inside:Bool→Bool→Nat)(outside:Bool→Nat)(initialCap:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:inside false initialCap≤q+1)
    (F m start L w width T origin i W:A.α)
    (hNameBound:∀j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) j a p→ltP A a width)
    (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
    (hTrace:PrefixGood3253 A P (N q) (N b) (A.mul (N 3) m) T T (embedWord2973 A raw) W F)
    (hMachine:ClauseMachine3450 raw q b inside)(hClose:ClauseCloseCert3537 raw q b inside outside)
    (hWidth:leP A (sc M width) T)
    (hTape:WitnessTape3434 A P (N q) (N b) (A.mul (N 3) m) T origin W w width)
    (hBase:EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin i W (N s0) (tokenIp3458 A P start) A.zero)
    (hOpen:StdToken3442 raw q b s0 s1 s2 (inside false initialCap) 1 1 1 2 1 2)
    (hBudget:leP A (next3_3442 A P (A.add (next3_3442 A P i) (A.mul (N 4) L))) T):
    ∃r ip:A.α,∃hit cap:Bool,
      (hit=true↔RawHitI M (RawWindowCode M (GlobalRawCode M F m) start L) (fun j=>(M).bit j w))∧
      (cap=true↔initialCap=true∨∃j a p,RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) start L) j a p∧A.succ a=width)∧
      leP A r (A.add i (A.add (A.mul (N 4) L) (N 6)))∧
      (hit=true→ip=tokenIp3458 A P (A.add start L))∧
      EchoFrame3426 A P (N q) (N b) (A.mul (N 3) m) T origin r W (N (if hit then outside cap else 228)) ip A.zero:=by
  obtain ⟨g,hRoster⟩:=rosterExists3466 A P F m start L width hGrammar hNameBound
  let startRow:=next3_3442 A P i
  let T0:=A.add startRow (A.mul (N 4) L)
  let n:=A.mul (N 3) m
  have hT0:leP A T0 T:=le_trans A C _ _ _ (next3Le3442 A P _) hBudget
  have hStart:leP A startRow T0:=add_ge_left A _ _
  obtain ⟨plan,hCount,hr0,hip0,hNames,hPol,hRows,hIps,hRaw,hCloseRaw⟩:=affineSchedule3474 A P g F m start L width startRow T0 hRoster (le_refl A C _)
  have hLast:leP A (row3450 A P plan plan.count) T0:=lastRowBudget3458 A P plan n T0 F width hRaw (hr0 ▸ hStart)
  have hPay3:leP A (next3_3442 A P (row3450 A P plan plan.count)) T:=by
    apply le_trans A C _ _ _ _ hBudget
    rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
    exact add_mono_left A C _ _ _ hLast
  have hCloseTime:ltP A (sc M (sc M (row3450 A P plan plan.count))) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) hPay3
  have hOpenTime:ltP A (sc M (sc M i)) T:=lt_le_trans A C _ _ _ (next3Lt3442 A P _) (le_trans A C _ _ _ hStart hT0)
  obtain ⟨ep,hEnd,hOpenCode,_,_⟩:=hGrammar.2
  have hCode:GlobalRawCode M F m start (nv M 0):=by
    have hx:=hOpenCode.2
    change GlobalRawCode M F m (A.add start A.zero) _ at hx
    rw [(C).add0] at hx;exact hx
  have hOpenRaw:=rawToken3458 A P F m start 0 hCode
  have hFirstIp:ip3450 A P plan A.zero=next3_3442 A P (tokenIp3458 A P start):=hip0.trans (tokenIpNext3458 A P start)
  obtain ⟨hit,cap,hH,hC,hFrame⟩:=openCompleteClause3537 A P raw q b s0 s1 s2 inside outside initialCap hs0 hs1 hs2 hs3 plan
    n T origin i (tokenIp3458 A P start) W F w width hTrace hMachine (rawScheduleBudget3458 A P plan n T0 T F width hRaw hT0)
    hClose hWidth hTape hBase hOpenTime hOpenRaw hOpen hr0 hFirstIp hCloseTime hCloseRaw
  let r:=next3_3442 A P (row3450 A P plan plan.count)
  let ip:=if hit then next3_3442 A P (ip3450 A P plan plan.count) else sc M (sc M (ip3450 A P plan plan.count))
  have hPC:(∃j,ltP A j plan.count∧litTruth3450 A P plan w j)↔RosterHit3466 A P g w g.count:=by
    rw [hCount];unfold RosterHit3466
    apply exists_congr;intro j
    constructor
    · rintro ⟨hj,hv⟩;exact ⟨hj,(planRosterTruth3466 A P g plan w j (hNames j hj) (hPol j hj)).mp hv⟩
    · rintro ⟨hj,hv⟩;exact ⟨hj,(planRosterTruth3466 A P g plan w j (hNames j hj) (hPol j hj)).mpr hv⟩
  have hCC:(∃j,ltP A j plan.count∧A.succ (var3450 A P plan j)=width)↔
      (∃j,ltP A j g.count∧A.succ (name3458 A P g j)=width):=by
    rw [hCount]
    apply exists_congr;intro j
    constructor
    · rintro ⟨hj,h⟩;exact ⟨hj,hNames j hj ▸ h⟩
    · rintro ⟨hj,h⟩;exact ⟨hj,(hNames j hj).symm ▸ h⟩
  refine ⟨r,ip,hit,cap,hH.trans (hPC.trans (rosterRawHit3466 A P g w F m start L width hRoster hGrammar).symm),
    hC.trans (or_congr Iff.rfl (hCC.trans (rosterCap3464 A P g F m start L width hRoster hGrammar))),?_,?_,hFrame⟩
  · have hr:leP A r (next3_3442 A P T0):=by
      unfold r
      rw [next3Add3458 A P,next3Add3458 A P,add_comm A C (row3450 A P plan plan.count) (N 3),add_comm A C T0 (N 3)]
      exact add_mono_left A C _ _ _ hLast
    have hEq:next3_3442 A P T0=A.add i (A.add (A.mul (N 4) L) (N 6)):=by
      unfold T0 startRow
      rw [next3Add3458 A P,next3Add3458 A P]
      letI : Std.Associative A.add := ⟨add_assoc A C⟩
      letI : Std.Commutative A.add := ⟨add_comm A C⟩
      calc
        _ = A.add i (A.add (A.mul (N 4) L) (A.add (N 3) (N 3))):=by ac_rfl
        _ = _ :=by rw [←numAdd2973 A P]
    exact hEq ▸ hr
  · intro hh
    simp only [ip,hh,if_true]
    rw [hIps _ (by rw [hCount];exact le_refl A C _),hCount]
    have hEndCursor:=closeUnique3466 A P F m start L _ ep hGrammar hEnd hRoster.close
    rw [hEndCursor,←tokenIpNext3458 A P,←(C).addS,←show suc M ep=A.succ ep from scEq3005 A P ep]
    rw [hEnd]
#print axioms actualClause3537
end ATG.PAResearch.A3537
