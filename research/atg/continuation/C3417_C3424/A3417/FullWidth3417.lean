import OuterToken3417
import WidthCtxTrace3409
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem finishPay(t d mx m T:A.α)(ht:leP A t (paidRow A m (tokenBudget A m)))
    (hd:leP A d mx)(hmx:leP A mx m)(hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    leP A (sc M (A.add (sc M t) d)) (paidRow A (A.succ m) (tokenBudget A m))∧ltP A (A.add (sc M t) d) T:=by
  have hdm:leP A d m:=le_trans A C _ _ _ hd hmx
  have hd2:leP A (A.succ (A.succ d)) (tokenBudget A m):=by
    unfold tokenBudget
    have hh:=succMono A P _ _ (succMono A P _ _ hdm)
    exact le_trans A C _ _ _ hh (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _)))
  have he:sc M (A.add (sc M t) d)=A.add t (A.succ (A.succ d)):=by
    rw [scEq3005 A P,scEq3005 A P,succ_add A C,(C).addS,(C).addS]
  have hpay:leP A (sc M (A.add (sc M t) d)) (paidRow A (A.succ m) (tokenBudget A m)):=by
    rw [he,paidSucc A P]
    apply le_trans A C _ (A.add t (tokenBudget A m)) _
    · exact add_mono_left A C _ _ _ hd2
    · rw [add_comm A C t _,add_comm A C (paidRow A m (tokenBudget A m)) _]
      exact add_mono_left A C _ _ _ ht
  have hh:=le_trans A C _ _ _ hpay hT
  rw [scEq3005 A P] at hh
  exact ⟨hpay,(succ_le_lt A C _ _).mp hh⟩

-- Complete original width scan to state10, arbitrary marked input with
-- integral 3-bit-token length. No assumed completed intermediate phase.
include P in
theorem fullWidth(ρ:A.Env)(m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hn:n=A.mul m (num M 3))
    (hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    ∃t run mx d,leP A t (paidRow A m (tokenBudget A m))∧leP A run mx∧leP A mx m∧
      A.add run d=mx∧leP A (sc M (A.add (sc M t) d)) (paidRow A (A.succ m) (tokenBudget A m))∧
      MarkedWidthFrame A P q b n T (sc M (A.add (sc M t) d)) (sc M n) mx W:=by
  obtain ⟨t,run,mx,ht,hr,hmx,hf⟩:=tokenAll A P ρ m q b n T e W F ctx hWrap hn hT m (le_refl A C _)
  have hip:tokenPos A P m=sc M n:=by unfold tokenPos;rw [hn,scEq3005 A P]
  rw [hip] at hf
  obtain ⟨d,hd⟩:=hr
  have hdle:leP A d mx:=by rw [←hd];exact add_ge_right A C _ _
  obtain ⟨hpay,hEnd⟩:=finishPay A P t d mx m T ht hdle hmx hT
  exact ⟨t,run,mx,d,ht,⟨d,hd⟩,hmx,hd,hpay,finishWidth A P ρ q b n T t e W F run mx d ctx hd hEnd hf⟩

-- The static-code-only construction supplies the genuine history and
-- sufficient explicit arithmetic horizon in each arbitrary PA model.
include P in
theorem compiledFullWidth(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,(M).length F=sc M (A.mul m (num M 3))→(M).bit (A.mul m (num M 3)) F→
      ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) e' W F∧
       leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A mx m∧
       MarkedWidthFrame A P (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) row (sc M (A.mul m (num M 3))) mx W:=by
  obtain ⟨b',e',hgen⟩:=compiledWidthCtx A P q b e R hs
  refine ⟨b',e',fun m F hlen hbit=>?_⟩
  let n:=A.mul m (num M 3)
  let T:=paidRow A (A.succ m) (tokenBudget A m)
  obtain ⟨W,hctx⟩:=hgen n T F hlen hbit
  obtain ⟨t,run,mx,d,ht,hr,hmx,hd,hpay,hf⟩:=fullWidth A P (wrapParams A P q b e R) m (wrapQ A P q) b' n T e' W F hctx rfl rfl (le_refl A C _)
  exact ⟨W,sc M (A.add (sc M t) d),mx,hctx,hpay,hmx,hf⟩

#print axioms finishPay
#print axioms fullWidth
#print axioms compiledFullWidth
end ATG.PAResearch.A3417
