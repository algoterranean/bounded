import BoundStandard2749
namespace ATG.PAResearch.L2749
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem bound_direct_leaf {c:A.α}(h:BoundNewLeafRel A P c):BoundProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)

theorem bound_direct {t f g c:A.α}(ht:TermGuard A P t)(hs:SubFormGuard A P t f g)
    (hc:c∈boundedLeavesM A t f g):BoundProvRel A P c:=
  bound_direct_leaf A P (Or.inr ⟨t,f,g,ht,hs,hc⟩)

-- Arithmetic term encoding the open bounded body with var0 code=0,
-- skipping count and current bound numeral code in environment.
def bodyMap:TS
  | 0=>.zero
  | i+1=>.var (i+2)

theorem bodyMap_eval (σ:A.Env)(k u:A.α){p:DFormula}(f:QF p):
    teval A (push u (push k σ)) (substT bodyMap (qfRowCode f))=qfCodeM A (push A.zero σ) f:=by
  rw [Arithmetic.substT_eval]
  have h:Arithmetic.envT A (push u (push k σ)) bodyMap=push A.zero σ:=by
    funext i;cases i <;> rfl
  rw [h,qfRowCode_eval]

-- Literal induction state: a proof of each of the first k instances
-- entails, for every exact numeral code for k, a proof of the actual
-- historical bounded universal formula, in the NEW bounded schema trace.
noncomputable def boundStateD {p:DFormula}(f:QF p):DFormula:=
  .imp (rowProofsD (qfRowCode f)) (.all (.imp (numeralAt (.var 1) (.var 0))
    (boundProvAt (boundedAllT (.var 0) (substT bodyMap (qfRowCode f))))))

theorem boundState_model (σ:A.Env)(k:A.α){p:DFormula}(f:QF p):
    feval A (push k σ) (boundStateD f)↔
    (RowProofs A P (qfRowCode f) σ k→∀u,NumRel A P k u→
      BoundProvRel A P (boundedAllM A u (qfCodeM A (push A.zero σ) f))):=by
  change (feval A (push k σ) (rowProofsD (qfRowCode f))→
    ∀u,feval A (push u (push k σ)) (numeralAt (.var 1) (.var 0))→
      feval A (push u (push k σ)) (boundProvAt (boundedAllT (.var 0) (substT bodyMap (qfRowCode f)))))↔_
  simp only [rowProofs_model A P,numeralAt_model A P,boundProvAt_model A P,boundedAll_eval,bodyMap_eval]
  rfl

-- Direct PA induction on the actual finite range, assembling actual
-- proof codes with the two bounded-schema leaves and genuine internal MP.
-- Standard correspondence of this new predicate is conditional on the
-- separately recorded BoundedSchemaHilbert (two derived schemas).
theorem bounded_all_synthesis (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))
    (k u:A.α){p:DFormula}(f:QF p)(hu:NumRel A P k u)
    (h:RowProofs A P (qfRowCode f) σ k):
    BoundProvRel A P (boundedAllM A u (qfCodeM A (push A.zero σ) f)):=by
  have hx (z:A.α):feval A (push z σ) (boundStateD f)↔
    (RowProofs A P (qfRowCode f) σ z→∀u,NumRel A P z u→
      BoundProvRel A P (boundedAllM A u (qfCodeM A (push A.zero σ) f))):=boundState_model A P σ z f
  have hb:feval A (push A.zero σ) (boundStateD f):=by
    apply (hx _).mpr
    intro _ u hu
    have he:u=zeroCodeM A:=(numRel_zero A P u).mp hu
    rw [he]
    exact bound_direct A P (guard_zero A P) (fixedQF_subGuard A P σ hσ (zeroCodeM A) f)
      (by simp [boundedLeavesM])
  have hs (z:A.α)(hz:feval A (push z σ) (boundStateD f)):feval A (push (A.succ z) σ) (boundStateD f):=by
    apply (hx _).mpr
    intro hrows u hu
    obtain ⟨w,hw,he⟩:=(numRel_succ A P z u).mp hu
    have hpre:RowProofs A P (qfRowCode f) σ z:=fun i hi=>hrows i (lt_trans A C _ _ _ hi (lt_self_succ A C z))
    have old:BoundProvRel A P (boundedAllM A w (qfCodeM A (push A.zero σ) f)):=(hx _).mp hz hpre w hw
    obtain ⟨v,hv,hp⟩:=hrows z (lt_self_succ A C z)
    have hvw:v=w:=numRel_same A P hv hw
    rw [hvw,qfRowCode_eval] at hp
    have hinst:=quantProv_embeds A P hp
    have hsub:=fixedQF_subGuard A P σ hσ w f
    have hstep:=bound_direct A P (numeral_guard A P hw) hsub
      (c:=impM A (boundedAllM A w (qfCodeM A (push A.zero σ) f))
        (impM A (qfCodeM A (push w σ) f) (boundedAllM A (succCodeM A w) (qfCodeM A (push A.zero σ) f))))
      (by simp [boundedLeavesM])
    rw [he]
    exact bound_provRel_MP A P (bound_provRel_MP A P hstep old) hinst
  exact (hx _).mp (P.2 (boundStateD f) σ hb hs k) h u hu

-- Use actual QF truth (not an assumed proof roster) to obtain the literal
-- bounded universal proof in the new predicate. This covers arbitrary
-- nonstandard bound and witnesses, but must not be reported as verified
-- original-Hilbert proof before the two derived schemas are formalized.
theorem qf_bounded_all_true (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k u:A.α){p:DFormula}(f:QF p)(hu:NumRel A P k u)
    (h:∀i,ltP A i k→feval A (push i ρ) p):
    BoundProvRel A P (boundedAllM A u (qfCodeM A (push A.zero σ) f)):=by
  apply bounded_all_synthesis A P σ (fun i=>numeral_guard A P (hσ i)) k u f hu
  intro i hi
  obtain ⟨w,hw,_⟩:=numRel_total A P i
  refine ⟨w,hw,?_⟩
  rw [qfRowCode_eval]
  have henv:∀j,NumRel A P (push i ρ j) (push w σ j):=by
    intro j;cases j with
    | zero=>exact hw
    | succ j=>exact hσ j
  exact propProv_embeds A P ((qf_proof A P (push i ρ) (push w σ) henv f).1 (h i hi))

#print axioms bound_direct
#print axioms bodyMap_eval
#print axioms boundState_model
#print axioms bounded_all_synthesis
#print axioms qf_bounded_all_true
end ATG.PAResearch.L2749
