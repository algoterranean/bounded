import ClausePhase3450
namespace ATG.PAResearch.L3450
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346 ATG.PAResearch.L3402 ATG.PAResearch.L3442
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval beta)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- Source local event, not cumulative flag or physical state.
-- [v,j,varA,varB,signs,w,width] after variable-address binder.
def truthEventD3450:DFormula:=.ex (dand (dbeta (.var 2) (.var 3) (.var 1) (.var 0))
  (iffD3402 (bitD (.var 4) (.var 1)) (bitD (.var 5) (.var 0))))
def widthEventD3450:DFormula:=.ex (dand (dbeta (.var 2) (.var 3) (.var 1) (.var 0))
  (.eq (.succ (.var 0)) (.var 6)))
def eventsEnv3450(A:Arithmetic.{0})(plan:ClausePlan3450 A)(w width:A.α):A.Env:=
  fun i=>if i=0 then plan.varA else if i=1 then plan.varB else if i=2 then plan.signs else if i=3 then w else width

theorem truthEventExact3450(plan:ClausePlan3450 A)(w width j:A.α):
    feval E (Arithmetic.push j (eventsEnv3450 A plan w width)) truthEventD3450↔litTruth3450 A P plan w j:=by
  classical
  unfold truthEventD3450
  change (∃v,feval E (Arithmetic.push v (Arithmetic.push j (eventsEnv3450 A plan w width))) (dand _ _))↔_
  constructor
  · rintro ⟨v,hv⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,iffDExact3402 A P,bitD_internal E H Q,bitD_internal E H Q] at hv
    change v=var3450 A P plan j∧((M).bit j plan.signs↔(M).bit v w) at hv
    obtain ⟨he,hbit⟩:=hv
    subst v
    unfold litTruth3450 pos3450
    by_cases h:(M).bit j plan.signs
    · simpa [h] using hbit.mp h
    · simpa [h] using fun hv=>h (hbit.mpr hv)
  · intro hl
    refine ⟨var3450 A P plan j,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,iffDExact3402 A P,bitD_internal E H Q,bitD_internal E H Q]
    refine ⟨rfl,?_⟩
    change (M).bit j plan.signs↔(M).bit (var3450 A P plan j) w
    unfold litTruth3450 pos3450 at hl
    by_cases h:(M).bit j plan.signs <;> simp [h] at hl ⊢ <;> exact hl

theorem widthEventExact3450(plan:ClausePlan3450 A)(w width j:A.α):
    feval E (Arithmetic.push j (eventsEnv3450 A plan w width)) widthEventD3450↔A.succ (var3450 A P plan j)=width:=by
  unfold widthEventD3450
  change (∃v,feval E (Arithmetic.push v (Arithmetic.push j (eventsEnv3450 A plan w width))) (dand _ _))↔_
  constructor
  · rintro ⟨v,hv⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H] at hv
    change v=var3450 A P plan j∧A.succ v=width at hv
    rw [←hv.1];exact hv.2
  · intro he
    refine ⟨var3450 A P plan j,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H];exact ⟨rfl,he⟩

include P in
theorem actualEvents3450(plan:ClausePlan3450 A)(w width:A.α):
    ∃truth reaches:A.α,
      (∀j,ltP A j plan.count→((M).bit j truth↔litTruth3450 A P plan w j))∧
      (∀j,ltP A j plan.count→((M).bit j reaches↔A.succ (var3450 A P plan j)=width)):=by
  obtain ⟨truth,_,htruth,_⟩:=actual_marked_comprehension A P truthEventD3450 plan.count (eventsEnv3450 A plan w width)
  obtain ⟨reaches,_,hreach,_⟩:=actual_marked_comprehension A P widthEventD3450 plan.count (eventsEnv3450 A plan w width)
  exact ⟨truth,reaches,fun j hj=>(htruth j hj).trans (truthEventExact3450 A P plan w width j),
    fun j hj=>(hreach j hj).trans (widthEventExact3450 A P plan w width j)⟩

-- Construct (not assume) cumulative flag word at every internally
-- many index, directly by literal PA marked comprehension.
include P in
theorem prefixFlagWord3450(L events:A.α)(initial:Bool):
    ∃flags:A.α,
      (∀j,leP A j L→((M).bit j flags↔initial=true∨∃k,ltP A k j∧(M).bit k events))∧
      ((M).bit A.zero flags↔initial=true)∧
      (∀j,ltP A j L→((M).bit (A.succ j) flags↔(M).bit j flags∨(M).bit j events)):=by
  obtain ⟨flags,_,hf,_⟩:=actual_marked_comprehension A P (prefixD3442 (.var 0) (.var 1) initial) (A.succ L) (fun _=>events)
  have hAll(j:A.α)(hj:leP A j L):((M).bit j flags↔initial=true∨∃k,ltP A k j∧(M).bit k events):=
    (hf j ((lt_succ_le A C _ _).mpr hj)).trans (prefixExact3442 A P _ _ _ _)
  refine ⟨flags,hAll,?_,?_⟩
  · rw [hAll A.zero (zero_le A C _)]
    exact ⟨fun h=>h.elim id (fun ⟨j,hj,_⟩=>False.elim (not_lt_zero A C _ hj)),Or.inl⟩
  · intro j hj
    rw [hAll (A.succ j) ((succ_le_lt A C _ _).mpr hj),hAll j (lt_le A _ _ hj)]
    constructor
    · intro h
      rcases h with hinit|⟨k,hk,he⟩
      · exact Or.inl (Or.inl hinit)
      · rcases (lt_succ_cases A C _ _).mp hk with hl|heq
        · exact Or.inl (Or.inr ⟨k,hl,he⟩)
        · subst k;exact Or.inr he
    · intro h
      rcases h with (hinit|⟨k,hk,he⟩)|he
      · exact Or.inl hinit
      · exact Or.inr ⟨k,(lt_succ_cases A C _ _).mpr (Or.inl hk),he⟩
      · exact Or.inr ⟨j,lt_self_succ A C _,he⟩

-- Actual modeled flag words on source literal roster. No supplied
-- cumulative flag schedule or final semantic result: existence and
-- local recurrence are derived entirely by actual PA comprehension.
include P in
theorem generatedFlags3450(plan:ClausePlan3450 A)(w width:A.α)(initialCap:Bool):
    ∃Hf Cf:A.α,¬(M).bit A.zero Hf∧((M).bit A.zero Cf↔initialCap=true)∧
      (∀j,ltP A j plan.count→((M).bit (A.succ j) Hf↔(M).bit j Hf∨litTruth3450 A P plan w j))∧
      (∀j,ltP A j plan.count→((M).bit (A.succ j) Cf↔(M).bit j Cf∨A.succ (var3450 A P plan j)=width))∧
      (∀j,leP A j plan.count→((M).bit j Hf↔∃k,ltP A k j∧litTruth3450 A P plan w k))∧
      (∀j,leP A j plan.count→((M).bit j Cf↔initialCap=true∨∃k,ltP A k j∧A.succ (var3450 A P plan k)=width)):=by
  obtain ⟨truth,reaches,hTruth,hReach⟩:=actualEvents3450 A P plan w width
  obtain ⟨Hf,hHall,hH0,hHstep⟩:=prefixFlagWord3450 A P plan.count truth false
  obtain ⟨Cf,hCall,hC0,hCstep⟩:=prefixFlagWord3450 A P plan.count reaches initialCap
  refine ⟨Hf,Cf,by simpa using hH0,hC0,?_,?_,?_,?_⟩
  · intro j hj;rw [hHstep j hj,hTruth j hj]
  · intro j hj;rw [hCstep j hj,hReach j hj]
  · intro j hj
    rw [hHall j hj];simp only [Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨k,hk,hb⟩;exact ⟨k,hk,(hTruth k (lt_le_trans A C _ _ _ hk hj)).mp hb⟩
    · rintro ⟨k,hk,hb⟩;exact ⟨k,hk,(hTruth k (lt_le_trans A C _ _ _ hk hj)).mpr hb⟩
  · intro j hj
    rw [hCall j hj]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨k,hk,hb⟩;exact ⟨k,hk,(hReach k (lt_le_trans A C _ _ _ hk hj)).mp hb⟩
    · rintro ⟨k,hk,hb⟩;exact ⟨k,hk,(hReach k (lt_le_trans A C _ _ _ hk hj)).mpr hb⟩
#print axioms truthEventExact3450
#print axioms widthEventExact3450
#print axioms actualEvents3450
#print axioms prefixFlagWord3450
#print axioms generatedFlags3450
end ATG.PAResearch.L3450
