import AdvancePrefix3149
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "τ" => parserTime3093 A P

-- Common paid budget per trial, independent of assignment and first
-- failure location. τ(N) already includes every possible rewind.
noncomputable def trialBudget3157(N u v:A.α):A.α:=
  A.add (A.add (A.add (τ u v N) (A.mul three N)) (A.mul three N)) (A.succ (A.succ (A.mul three N)))

include P in
theorem trialBudgetPositive3157(N u v:A.α):ltP A A.zero (trialBudget3157 A P N u v):=by
  unfold trialBudget3157
  exact lt_le_trans A C _ _ _ (succ_pos A C _) (add_ge_right A C _ _)

include P in
theorem trialFinishBound3157(F N u v origin bad B ep cut:A.α)
    (hb:ClauseGrammarI M B (RawWindowCode M (GlobalRawCode M F N) bad B))
    (hep:A.succ ep=B)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hc:ltP A cut (A.mul three N)):
    leP A (A.add (A.add (A.add (A.add origin (τ u v (A.add bad B))) (A.succ cut)) (A.succ cut))
      (A.succ (s3 (A.mul three (A.add bad ep)))))
      (A.add origin (trialBudget3157 A P N u v)):=by
  let n:=A.mul three N
  have hN:=clauseEndBound3141 A P F N bad B hb
  have hτ:=parserTimeMono3109 A P F N u v _ _ hcount hN (le_refl A C _)
  have hcut:leP A (A.succ cut) n:=(succ_le_lt A C _ _).mpr hc
  have hhead:leP A (A.succ (s3 (A.mul three (A.add bad ep)))) (A.succ (A.succ n)):=by
    have hh:s3 (A.mul three (A.add bad ep))=A.mul three (A.add bad B):=by rw [←hep,(C).addS,tokenAdvance3085 A P]
    rw [hh]
    have hm:=mul_mono_left A C _ _ three hN
    have hsucc:leP A (A.succ (A.mul three (A.add bad B))) (A.succ n):=by
      obtain ⟨d,hd⟩:=hm
      exact ⟨d,by rw [succ_add A C,hd]⟩
    exact le_trans A C _ _ _ hsucc (lt_le A _ _ (lt_self_succ A C _))
  have addBoth(a b c d:A.α)(ha:leP A a b)(hc:leP A c d):leP A (A.add a c) (A.add b d):=by
    have hh:=add_mono_left A C _ _ c ha
    rw [add_comm A C c a,add_comm A C c b] at hh
    exact le_trans A C _ _ _ hh (add_mono_left A C _ _ b hc)
  unfold trialBudget3157
  simp only [←add_assoc A C]
  exact addBoth _ _ _ _ (addBoth _ _ _ _ (addBoth _ _ _ _ (add_mono_left A C _ _ origin hτ) hcut) hcut) hhead

include P in
theorem trialAcceptBound3157(N u v origin:A.α):
    leP A (A.add origin (A.succ (τ u v N))) (A.add origin (trialBudget3157 A P N u v)):=by
  apply add_mono_left A C
  unfold trialBudget3157
  rw [(C).addS,(C).addS]
  obtain ⟨d,hd⟩:=le_trans A C _ _ _ (add_ge_left A (τ u v N) (A.mul three N))
    (le_trans A C _ _ _ (add_ge_left A _ (A.mul three N)) (add_ge_left A _ (A.mul three N)))
  exact ⟨A.succ d,by rw [succ_add A C,(C).addS,hd]⟩

-- Uniform bound maintained at each numeric assignment counter. The
-- next trial uses ≤budget additional physical time, so common T
-- can pay all internally many assignments without a new per-trial cap.
include P in
theorem roomAdvance3157(init k budget origin finish:A.α)
    (ho:leP A origin (A.add init (A.mul budget k)))
    (hf:leP A finish (A.add origin budget)):
    leP A finish (A.add init (A.mul budget (A.succ k))):=by
  rw [(C).mulS,←add_assoc A C]
  have hh:=add_mono_left A C _ _ budget ho
  rw [add_comm A C budget origin,add_comm A C budget (A.add init (A.mul budget k))] at hh
  exact le_trans A C _ _ _ hf hh

#print axioms trialBudgetPositive3157
#print axioms trialFinishBound3157
#print axioms trialAcceptBound3157
#print axioms roomAdvance3157
end ATG.PAResearch.L2781
