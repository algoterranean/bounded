import Token3442
import RestoreSyntax3346
import CandidateSyntax3402
namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3346 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "M" => actual_PA_words A P

-- A literal PA induction over bit-roster flags. Initial flag is fixed
-- external Boolean. Prefix data are actual source witness-truth bits,
-- or exact width-hit bits at each literal; no cumulative answer assumed.
def prefixD3442(k w:PATerm)(initial:Bool):DFormula:=
  if initial then .eq .zero .zero else
    .ex (dand (dlt (.var 0) (liftT k)) (bitD (liftT w) (.var 0)))

theorem prefixExact3442(ρ:A.Env)(k w:PATerm)(initial:Bool):
    feval E ρ (prefixD3442 k w initial)↔
      (initial=true∨∃j,ltP A j (teval E ρ k)∧(M).bit j (teval E ρ w)):=by
  cases initial
  · unfold prefixD3442
    simp only [Bool.false_eq_true,if_false,false_or]
    change (∃j,feval E (Arithmetic.push j ρ) (dand (dlt _ _) (bitD _ _)))↔_
    apply exists_congr;intro j
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
    simp only [Arithmetic.liftT_eval,Arithmetic.teval,Arithmetic.push]
    rfl
  · simp [prefixD3442,Arithmetic.feval]

-- [k,L,flags,events]: flag at k iff some event at earlier index or init.
def foldD3442(initial:Bool):DFormula:=.imp (dle (.var 0) (.var 1))
  (iffD3402 (bitD (.var 2) (.var 0)) (prefixD3442 (.var 0) (.var 3) initial))
def foldEnv3442(A:Arithmetic.{0})(L flags events:A.α):A.Env:=
  fun i=>if i=0 then L else if i=1 then flags else events

theorem foldExact3442(k L flags events:A.α)(initial:Bool):
    feval E (Arithmetic.push k (foldEnv3442 A L flags events)) (foldD3442 initial)↔
    (leP A k L→((M).bit k flags↔initial=true∨∃j,ltP A j k∧(M).bit j events)):=by
  unfold foldD3442
  change (feval E _ (dle _ _)→feval E _ (iffD3402 _ _))↔_
  rw [Arithmetic.dle_eval E H]
  apply imp_congr Iff.rfl
  rw [iffDExact3402 A P,bitD_internal E H Q,prefixExact3442 A P]
  rfl

include P in
theorem foldEvents3442(L flags events k0:A.α)(initial:Bool)
    (hZero:(M).bit A.zero flags↔initial=true)
    (hStep:∀k,ltP A k L→((M).bit (A.succ k) flags↔(M).bit k flags∨(M).bit k events))
    (hk0:leP A k0 L):
    ((M).bit k0 flags↔initial=true∨∃j,ltP A j k0∧(M).bit j events):=by
  let ρ:=foldEnv3442 A L flags events
  have hb:feval E (Arithmetic.push A.zero ρ) (foldD3442 initial):=by
    apply (foldExact3442 A P _ _ _ _ _).mpr
    intro _
    rw [hZero]
    constructor
    · exact Or.inl
    · intro h
      rcases h with ht|⟨j,hj,_⟩
      · exact ht
      · exact False.elim (not_lt_zero A C _ hj)
  have hs(k:A.α)(hp:feval E (Arithmetic.push k ρ) (foldD3442 initial)):
      feval E (Arithmetic.push (A.succ k) ρ) (foldD3442 initial):=by
    apply (foldExact3442 A P _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k L:=(succ_le_lt A C _ _).mp hk
    have hprev:=(foldExact3442 A P _ _ _ _ _).mp hp (lt_le A _ _ hlt)
    rw [hStep k hlt,hprev]
    constructor
    · intro h
      rcases h with (hinit|⟨j,hj,he⟩)|he
      · exact Or.inl hinit
      · exact Or.inr ⟨j,(lt_succ_cases A C _ _).mpr (Or.inl hj),he⟩
      · exact Or.inr ⟨k,lt_self_succ A C _,he⟩
    · intro h
      rcases h with hinit|⟨j,hj,he⟩
      · exact Or.inl (Or.inl hinit)
      · rcases (lt_succ_cases A C _ _).mp hj with hlt|heq
        · exact Or.inl (Or.inr ⟨j,hlt,he⟩)
        · subst j;exact Or.inr he
  exact (foldExact3442 A P _ _ _ _ _).mp (expanded_induction A C (foldD3442 initial) ρ hb hs k0) hk0

-- Literal semantic recurrence in the actual model for a clause:
-- literalTruth[j] is true iff actual literal j is satisfied; capHit[j]
-- iff actual variable reaches width. Both cumulative flags are
-- determined for every internal prefix from ONLY local updates.
include P in
theorem clauseFlags3442(L Hf Cf literalTruth capHit k:A.α)(initialCap:Bool)
    (hHit0:¬(M).bit A.zero Hf)(hCap0:(M).bit A.zero Cf↔initialCap=true)
    (hHit:∀j,ltP A j L→((M).bit (A.succ j) Hf↔(M).bit j Hf∨(M).bit j literalTruth))
    (hCap:∀j,ltP A j L→((M).bit (A.succ j) Cf↔(M).bit j Cf∨(M).bit j capHit))
    (hk:leP A k L):
    ((M).bit k Hf↔∃j,ltP A j k∧(M).bit j literalTruth)∧
    ((M).bit k Cf↔initialCap=true∨∃j,ltP A j k∧(M).bit j capHit):=by
  have h0:(M).bit A.zero Hf↔false=true:=by simp [hHit0]
  have hH:=foldEvents3442 A P L Hf literalTruth k false h0 hHit hk
  exact ⟨by simpa using hH,foldEvents3442 A P L Cf capHit k initialCap hCap0 hCap hk⟩

#print axioms prefixExact3442
#print axioms foldExact3442
#print axioms foldEvents3442
#print axioms clauseFlags3442
end ATG.PAResearch.L3442
