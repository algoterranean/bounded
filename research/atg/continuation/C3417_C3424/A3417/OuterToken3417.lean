import TokenArithmetic3417
import WholeToken3409
import FinishWidth3409
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem tokenAdvance(ρ:A.Env)(k m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hn:n=A.mul m (num M 3))
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T)(hk:ltP A k m)
    (hf:TokenCore A P k (tokenBudget A m) q b n T W):
    TokenCore A P (A.succ k) (tokenBudget A m) q b n T W:=by
  obtain ⟨t,run,mx,ht,hr,hmx,hf⟩:=hf
  obtain ⟨hStroke,hOther,hRewind,ht0,ht1,ht2⟩:=elapsedPay A P t run mx k m T ht hr hmx hk hT
  obtain ⟨hi0,hi1,hi2⟩:=tokenInputPay A P k m n hk hn
  have ht1':ltP A (sc M t) T:=by rw [scEq3005 A P];exact ht1
  have ht2':ltP A (sc M (sc M t)) T:=by rw [scEq3005 A P,scEq3005 A P];exact ht2
  have hip0:ltP A (tokenPos A P k) (sc M n):=by rw [scEq3005 A P];exact hi0
  have hip1:ltP A (sc M (tokenPos A P k)) (sc M n):=by rw [scEq3005 A P,scEq3005 A P];exact hi1
  have hip2:ltP A (sc M (sc M (tokenPos A P k))) (sc M n):=by rw [scEq3005 A P,scEq3005 A P,scEq3005 A P];exact hi2
  have hp0:ltP A A.zero (tokenPos A P k):=succ_pos A C _
  have hp1:ltP A A.zero (sc M (tokenPos A P k)):=by rw [scEq3005 A P];exact succ_pos A C _
  have hp2:ltP A A.zero (sc M (sc M (tokenPos A P k))):=by rw [scEq3005 A P];exact succ_pos A C _
  obtain ⟨a0,ha0,ha0',h0⟩:=innerSymbol A P n (tokenPos A P k) F hp0 hip0
  obtain ⟨a1,ha1,ha1',h1⟩:=innerSymbol A P n (sc M (tokenPos A P k)) F hp1 hip1
  obtain ⟨a2,ha2,ha2',h2⟩:=innerSymbol A P n (sc M (sc M (tokenPos A P k))) F hp2 hip2
  have hR':ltP A (A.add (sc M (sc M (sc M t))) run) T:=by rw [sc3Exact A P];exact hRewind
  have hTok:=wholeToken A P ρ q b n T t e W F (tokenPos A P k) run mx a0 a1 a2 ctx hr ht0 ht1' ht2' hip0 hip1 hip2 hR'
    ha0 ha0' ha1 ha1' ha2 ha2' h0 h1 h2 hf
  dsimp only at hTok
  rw [sc3Exact A P t,sc3Exact A P (tokenPos A P k),←tokenPosNext A P] at hTok
  by_cases h:tokenValue a0 a1 a2=4
  · rw [if_pos h] at hTok
    have hMax:=widthMaxGrow A P run mx hr
    refine ⟨sc3 A t,A.succ run,maxStep A run mx,hStroke,hMax.1,?_,hTok⟩
    unfold maxStep
    split
    · exact le_trans A C _ _ _ hmx (lt_le A _ _ (lt_self_succ A C _))
    · exact succMono A P _ _ (le_trans A C _ _ _ hr hmx)
  · rw [if_neg h] at hTok
    exact ⟨A.succ (A.add (sc3 A t) run),A.zero,mx,hOther,zero_le A C _,
      le_trans A C _ _ _ hmx (lt_le A _ _ (lt_self_succ A C _)),hTok⟩

include P in
theorem tokenInitial(ρ:A.Env)(m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    TokenCore A P A.zero (tokenBudget A m) q b n T W:=by
  have ht:ltP A A.zero T:=lt_le_trans A C _ _ _ (succ_pos A C _) hT
  have hh:=widthInitial A P ρ q b n T e W F ctx hWrap ht
  refine ⟨sc M A.zero,A.zero,A.zero,?_,zero_le A C _,zero_le A C _,?_⟩
  · unfold paidRow;rw [zero_mul A C,scEq3005 A P];exact le_refl A C _
  · unfold tokenPos;rw [zero_mul A C];exact hh

-- Literal outer PA induction: every represented token index k≤m,
-- over any marked raw input of length n=3m in the genuine history,
-- has an actual token-boundary frame within the paid horizon.
include P in
theorem tokenAll(ρ:A.Env)(m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hn:n=A.mul m (num M 3))
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    ∀k,leP A k m→TokenCore A P k (tokenBudget A m) q b n T W:=by
  let η:=tokenEnv A m (tokenBudget A m) q b n T W
  have hb:feval E (Arithmetic.push A.zero η) tokenD:=
    (tokenExact A P _ _ _ _ _ _ _ _).mpr (fun _=>tokenInitial A P ρ m q b n T e W F ctx hWrap hT)
  have hs(k:A.α)(hprev:feval E (Arithmetic.push k η) tokenD):feval E (Arithmetic.push (A.succ k) η) tokenD:=by
    apply (tokenExact A P _ _ _ _ _ _ _ _).mpr
    intro hk
    have hlt:ltP A k m:=(succ_le_lt A C _ _).mp hk
    exact tokenAdvance A P ρ k m q b n T e W F ctx hn hT hlt ((tokenExact A P _ _ _ _ _ _ _ _).mp hprev (lt_le A _ _ hlt))
  intro k hk
  exact (tokenExact A P _ _ _ _ _ _ _ _).mp (expanded_induction A C tokenD η hb hs k) hk

#print axioms tokenAdvance
#print axioms tokenInitial
#print axioms tokenAll
end ATG.PAResearch.A3417
