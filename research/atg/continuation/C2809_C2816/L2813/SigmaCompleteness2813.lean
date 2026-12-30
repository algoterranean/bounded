import GodelConsequences2805
import OrderStandard2781
import NestedLiteral2773

namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2693 ATG.PAResearch.L2589
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2773
open ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval push)
set_option maxHeartbeats 4000000

theorem substT_fixes_bound2813 {d:Nat}{s:TS}
    (hs:∀i,i<d→s i=.var i){t:PATerm}(ht:TBound2805 d t):
    substT s t=t:=by
  induction t with
  | var i=>exact hs i ht
  | zero=>rfl
  | succ t ih=>exact congrArg PATerm.succ (ih ht)
  | add x y ih jh=>exact congrArg₂ PATerm.add (ih ht.1) (jh ht.2)
  | mul x y ih jh=>exact congrArg₂ PATerm.mul (ih ht.1) (jh ht.2)

theorem under_fixes_bound2813 {d:Nat}{s:TS}(hs:∀i,i<d→s i=.var i):
    ∀i,i<d+1→under s i=.var i:=by
  intro i hi
  cases i with
  | zero=>rfl
  | succ i=>
    change liftT (s i)=.var (i+1)
    rw [hs i (Nat.lt_of_succ_lt_succ hi)]
    rfl

theorem substF_fixes_bound2813 {d:Nat}{s:TS}
    (hs:∀i,i<d→s i=.var i){f:DFormula}(hf:FBound2805 d f):
    substF s f=f:=by
  induction f generalizing d s with
  | eq x y=>exact congrArg₂ DFormula.eq (substT_fixes_bound2813 hs hf.1) (substT_fixes_bound2813 hs hf.2)
  | neg p ih=>exact congrArg DFormula.neg (ih hs hf)
  | imp p q ih jh=>exact congrArg₂ DFormula.imp (ih hs hf.1) (jh hs hf.2)
  | all p ih=>exact congrArg DFormula.all (ih (under_fixes_bound2813 hs) hf)
  | ex p ih=>exact congrArg DFormula.ex (ih (under_fixes_bound2813 hs) hf)

theorem form_closed_standard2813 {p:DFormula}(hp:FBound2805 0 p)(σ:Nat→Nat):
    formM StandardNat (fun i=>gnumTerm (PATerm.numeral (σ i))) 0 p=gnumDF p:=by
  rw [form_standard]
  exact congrArg gnumDF (substF_fixes_bound2813 (by intro i hi;omega) hp)

-- Explicit arbitrarily nested existential block over actual Bounded syntax.
inductive ExBounded2813:DFormula→Type
  | base {f:DFormula}:Bounded f→ExBounded2813 f
  | ex {f:DFormula}:ExBounded2813 f→ExBounded2813 (.ex f)

theorem exBounded_truth_proof2813 (A:Arithmetic.{0})(P:ModelsPA A)
    {f:DFormula}(hf:ExBounded2813 f)(ρ σ:A.Env)
    (hn:∀i,NumRel A P (ρ i) (σ i))(ht:feval A ρ f):
    OrderProvRel A P (formM A σ 0 f):=by
  induction hf generalizing ρ σ with
  | base b=>exact (bounded_all_proof A P b _ _ hn).1 ht
  | ex b ih=>
    obtain ⟨x,hx⟩:=ht
    obtain ⟨w,hw,_⟩:=numRel_total A P x
    have henv:∀i,NumRel A P (push x ρ i) (push w σ i):=by
      intro i
      cases i with
      | zero=>exact hw
      | succ i=>exact hn i
    exact arbitrary_ex_intro A P σ (fun i=>numeral_guard A P (hn i)) w
      (numeral_guard A P hw) _ (ih _ _ henv hx)

-- True standard closed literal existential-bounded sentences have
-- actual verified Hilbert proofs, without a completeness oracle.
theorem exBounded_standard_complete2813 {f:DFormula}(hf:ExBounded2813 f)
    (hc:FBound2805 0 f)(ρ:Nat→Nat)(ht:feval StandardNat ρ f):
    Nonempty (HilbertPA f):=by
  let σ:Nat→Nat:=fun i=>gnumTerm (PATerm.numeral (ρ i))
  have hn:∀i,NumRel StandardNat StandardNat_PA (ρ i) (σ i):=
    fun i=>(numeralRel_standard (ρ i) (σ i)).mpr rfl
  have h:=exBounded_truth_proof2813 StandardNat StandardNat_PA hf ρ σ hn ht
  have he:formM StandardNat σ 0 f=gnumDF f:=form_closed_standard2813 hc ρ
  rw [he] at h
  exact (order_standard_trace_hilbert_iff f).mp h

#print axioms substF_fixes_bound2813
#print axioms form_closed_standard2813
#print axioms exBounded_truth_proof2813
#print axioms exBounded_standard_complete2813
end ATG.PAResearch.L2781
