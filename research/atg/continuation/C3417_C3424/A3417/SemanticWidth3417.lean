import ActualStats3417
import FullWidth3417
namespace ATG.PAResearch.A3417
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.ROOT3423
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Full actual physical width scan; unary metadata is semantically the
-- largest genuine raw stroke block, not just some represented length.
include P in
theorem semanticFullWidth(ρ:A.Env)(m q b n T e W F:A.α)
    (ctx:WidthCtx A P ρ q b n T e W F)(hWrap:q=wrapQ A P (ρ 2))
    (hn:n=A.mul m (num M 3))(hT:leP A (paidRow A (A.succ m) (tokenBudget A m)) T):
    ∃row mx,leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A mx m∧
      MaxRun A (RawStroke3423 A P F) m mx∧MarkedWidthFrame A P q b n T row (sc M n) mx W:=by
  obtain ⟨t,run,mx,ht,hr,hmx,hf,hRun,hMax⟩:=semanticTokenAll A P ρ m q b n T e W F ctx hWrap hn hT m (le_refl A C _)
  have hip:tokenPos A P m=sc M n:=by unfold tokenPos;rw [hn,scEq3005 A P]
  rw [hip] at hf
  obtain ⟨d,hd⟩:=hr
  have hdle:leP A d mx:=by rw [←hd];exact add_ge_right A C _ _
  obtain ⟨hpay,hEnd⟩:=finishPay A P t d mx m T ht hdle hmx hT
  exact ⟨sc M (A.add (sc M t) d),mx,hpay,hmx,hMax,finishWidth A P ρ q b n T t e W F run mx d ctx hd hEnd hf⟩

-- Source actual historical decision syntax alone, all internal marked
-- triple-token inputs. Actual compiled history and quadratic horizon
-- are produced inside the arbitrary model, then exact width obtained.
include P in
theorem compiledSemanticWidth(q b e R:A.α)
    (hs:Eval M (fun i=>if i=0 then q else b) (fun i=>if i=0 then e else R) (staticFormula .decision)):
    ∃b' e',∀m F,(M).length F=sc M (A.mul m (num M 3))→(M).bit (A.mul m (num M 3)) F→
      ∃W row mx,WidthCtx A P (wrapParams A P q b e R) (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) e' W F∧
       leP A row (paidRow A (A.succ m) (tokenBudget A m))∧leP A mx m∧MaxRun A (RawStroke3423 A P F) m mx∧
       MarkedWidthFrame A P (wrapQ A P q) b' (A.mul m (num M 3)) (paidRow A (A.succ m) (tokenBudget A m)) row (sc M (A.mul m (num M 3))) mx W:=by
  obtain ⟨b',e',hgen⟩:=compiledWidthCtx A P q b e R hs
  refine ⟨b',e',fun m F hlen hbit=>?_⟩
  let n:=A.mul m (num M 3)
  let T:=paidRow A (A.succ m) (tokenBudget A m)
  obtain ⟨W,hctx⟩:=hgen n T F hlen hbit
  obtain ⟨row,mx,hpay,hmx,hMax,hf⟩:=semanticFullWidth A P (wrapParams A P q b e R) m (wrapQ A P q) b' n T e' W F hctx rfl rfl (le_refl A C _)
  exact ⟨W,row,mx,hctx,hpay,hmx,hMax,hf⟩

#print axioms semanticFullWidth
#print axioms compiledSemanticWidth
end ATG.PAResearch.A3417
