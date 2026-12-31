import FullHit3466
import GrammarSchedule3458
namespace ATG.PAResearch.L3466
open ATG.PAResearch.L3458
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426 ATG.PAResearch.L3434 ATG.PAResearch.L3442 ATG.PAResearch.L3450
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "M" => actual_PA_words A P
local notation "N" => num M
noncomputable local instance : DecidableEq A.α := Classical.decEq _

include P in
theorem signedSchedule3466(g:GrammarRoster3458 A)(F m start L width startRow T:A.α)
    (hRoster:GrammarRosterGood3458 A P g F m start L width)
    (hBudget:leP A (A.add startRow (A.mul (N 4) L)) T):
    ∃plan:ClausePlan3450 A,
      plan.count=g.count∧
      row3450 A P plan A.zero=startRow∧
      ip3450 A P plan A.zero=tokenIp3458 A P (A.succ start)∧
      (∀k,ltP A k g.count→var3450 A P plan k=name3458 A P g k)∧
      (∀k,ltP A k g.count→(pos3450 A P plan k=true↔pol3458 A P g k=(M).one))∧
      ClauseRawSchedule3450 A P plan (A.mul (N 3) m) T F width∧
      RawToken3442 A P (A.mul (N 3) m) F (ip3450 A P plan plan.count) 1 1 2:=by
  classical
  let startIp:=tokenIp3458 A P (A.succ start)
  obtain ⟨rA,rB,hRows⟩:=affineCollection3458 A P g.offsetA g.offsetB startRow (N 4) g.count
  obtain ⟨iA,iB,hIps⟩:=affineCollection3458 A P g.offsetA g.offsetB startIp (N 3) g.count
  obtain ⟨signs,hSigns⟩:=signCollection3458 A P g.polA g.polB g.count
  let plan:ClausePlan3450 A:=⟨g.count,rA,rB,iA,iB,g.nameA,g.nameB,signs,A.zero,A.zero⟩
  have hr(k:A.α)(hk:leP A k g.count):row3450 A P plan k=A.add startRow (A.mul (N 4) (offset3458 A P g k)):=hRows k hk
  have hi(k:A.α)(hk:leP A k g.count):ip3450 A P plan k=A.add startIp (A.mul (N 3) (offset3458 A P g k)):=hIps k hk
  have hIp(k:A.α)(hk:leP A k g.count):
      ip3450 A P plan k=tokenIp3458 A P (A.add start (A.succ (offset3458 A P g k))):=by
    rw [hi k hk]
    have he:A.add start (A.succ (offset3458 A P g k))=A.add (A.succ start) (offset3458 A P g k):=by
      rw [(C).addS,succ_add A C]
    rw [he,tokenIpAdd3458 A P]
    rfl
  have hV(k:A.α):var3450 A P plan k=name3458 A P g k:=rfl
  have hPol(k:A.α)(hk:ltP A k g.count):(pos3450 A P plan k=true↔pol3458 A P g k=(M).one):=by
    unfold pos3450
    change ((if (M).bit k signs then true else false)=true)↔_
    simp only [ite_eq_left_iff,Bool.false_eq_true,imp_false,not_not]
    exact hSigns k hk
  have hRowStep(k:A.α)(hk:ltP A k g.count):row3450 A P plan (A.succ k)=nextRow3450 A P plan k:=by
    rw [hr _ ((succ_le_lt A C _ _).mpr hk),hRoster.advances k hk,rowCost3458 A P,hr k (lt_le A _ _ hk),hV]
    rw [mul_add A C,add_assoc A C]
  have hIpStep(k:A.α)(hk:ltP A k g.count):ip3450 A P plan (A.succ k)=nextIp3450 A P plan k:=by
    rw [hi _ ((succ_le_lt A C _ _).mpr hk),hRoster.advances k hk,ipCost3458 A P,hi k (lt_le A _ _ hk),hV]
    rw [mul_add A C,add_assoc A C]
  have hPay(k:A.α)(hk:ltP A k g.count):leP A (nextRow3450 A P plan k) T:=by
    rw [←hRowStep k hk,hr _ ((succ_le_lt A C _ _).mpr hk)]
    apply le_trans A C _ _ _ (add_mono_left A C _ _ startRow (mul_mono_left A C _ _ (N 4) (hRoster.bounded _ ((succ_le_lt A C _ _).mpr hk)))) hBudget
  have hRaw(k:A.α)(hk:ltP A k g.count):RawToken3442 A P (A.mul (N 3) m) F (ip3450 A P plan k) 1 2 (if pos3450 A P plan k then 1 else 2)∧
      RawToken3442 A P (A.mul (N 3) m) F (next3_3442 A P (ip3450 A P plan k)) 2 1 1∧
      RawStrokeRun3434 A P (A.mul (N 3) m) (extraIp3450 A P plan k) F (var3450 A P plan k)∧
      RawToken3442 A P (A.mul (N 3) m) F (endIp3450 A P plan k) 2 1 2:=by
    obtain ⟨hs,hf,ht,he⟩:=literalRaw3458 A P F m start L (A.succ (offset3458 A P g k)) (name3458 A P g k) (pol3458 A P g k) (hRoster.literals k hk)
    have hIpEq:=hIp k (lt_le A _ _ hk)
    rw [←hIpEq] at hs hf ht he
    have hSign: (if pos3450 A P plan k then 1 else 2 :Nat)=if pol3458 A P g k=(M).one then 1 else 2:=by
      cases hp:pos3450 A P plan k
      · have hn:pol3458 A P g k≠(M).one:=fun hh=>Bool.noConfusion (hp.symm.trans ((hPol k hk).mpr hh))
        simp [hp,hn]
      · have heq:pol3458 A P g k=(M).one:=(hPol k hk).mp hp
        simp [hp,heq]
    exact ⟨hSign ▸ hs,hf,ht,he⟩
  have h0r:row3450 A P plan A.zero=startRow:=by
    rw [hr _ (zero_le A C _),hRoster.first,(C).mul0,(C).add0]
  have h0i:ip3450 A P plan A.zero=startIp:=by
    rw [hi _ (zero_le A C _),hRoster.first,(C).mul0,(C).add0]
  have hc:=rawToken3458 A P F m (A.add start (A.succ (offset3458 A P g g.count))) 1 hRoster.close.2
  rw [←hIp g.count (le_refl A C _)] at hc
  refine ⟨plan,rfl,h0r,h0i,fun k _=>hV k,hPol,?_,hc⟩
  exact ⟨hRoster.inRange,hPay,hRowStep,hIpStep,fun k hk=>(hRaw k hk).1,
    fun k hk=>(hRaw k hk).2.1,fun k hk=>(hRaw k hk).2.2.1,fun k hk=>(hRaw k hk).2.2.2⟩

include P in
theorem planRosterTruth3466(g:GrammarRoster3458 A)(plan:ClausePlan3450 A)(w k:A.α)
    (hName:var3450 A P plan k=name3458 A P g k)
    (hPol:pos3450 A P plan k=true↔pol3458 A P g k=(M).one):
    litTruth3450 A P plan w k↔((M).bit (name3458 A P g k) w↔pol3458 A P g k=(M).one):=by
  unfold litTruth3450
  rw [hName]
  cases h:pos3450 A P plan k
  · have hnp:pol3458 A P g k≠(M).one:=fun hp=>Bool.noConfusion (h.symm.trans (hPol.mpr hp))
    simp [h,hnp]
  · have hp:=hPol.mp h
    simp [h,hp]

#print axioms planRosterTruth3466
#print axioms signedSchedule3466
end ATG.PAResearch.L3466
