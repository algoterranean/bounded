import OrderOperands2789
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000

inductive BOrder:DFormula→Type
| atom (s t:PATerm):BOrder (.eq s t)
| lt (s t:PATerm):BOrder (dlt s t)
| le (s t:PATerm):BOrder (dle s t)
| neg {p}:BOrder p→BOrder (.neg p)
| imp {p q}:BOrder p→BOrder q→BOrder (.imp p q)
| all (t:PATerm){p}:BOrder p→BOrder (dallBelow t p)
| ex (t:PATerm){p}:BOrder p→BOrder (dexBelow t p)

variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem all_order_proof {p:DFormula}(f:BOrder p):∀ρ σ:A.Env,
    (∀i,NumRel A P (ρ i) (σ i))→
    (feval A ρ p→OrderProvRel A P (formM A σ 0 p))∧
    (¬feval A ρ p→OrderProvRel A P (negM A (formM A σ 0 p))):=by
  classical
  induction f with
  | atom s t=>
    intro ρ σ h
    change ((teval A ρ s=teval A ρ t)→OrderProvRel A P (eqCodeM A (formTermM A σ 0 s) (formTermM A σ 0 t)))∧
      ((teval A ρ s≠teval A ρ t)→OrderProvRel A P (negM A (eqCodeM A (formTermM A σ 0 s) (formTermM A σ 0 t))))
    rw [formTerm_zero,formTerm_zero]
    exact ⟨fun he=>subProv_embeds A P (generalProv_embeds A P (atomicOld A P (instantiated_eq_true A P ρ σ h s t he))),
      fun he=>subProv_embeds A P (generalProv_embeds A P (atomicOld A P (instantiated_eq_false A P ρ σ h s t he)))⟩
  | lt s t=>
    intro ρ σ h
    rw [dlt_eval_pure,form_lt A P]
    exact arbitrary_order_proof A P true ρ σ h s t
  | le s t=>
    intro ρ σ h
    rw [dle_eval_pure,form_le A P]
    exact arbitrary_order_proof A P false ρ σ h s t
  | @neg p f ih=>
    intro ρ σ h
    obtain ⟨hpos,hneg⟩:=ih ρ σ h
    exact ⟨hneg,fun hn=>order_dni A P (formGuard A P σ (fun i=>numeral_guard A P (h i)) p)
      (hpos (Classical.byContradiction hn))⟩
  | @imp p q f g ih jh=>
    intro ρ σ h
    have gp:=formGuard A P σ (fun i=>numeral_guard A P (h i)) p
    have gq:=formGuard A P σ (fun i=>numeral_guard A P (h i)) q
    obtain ⟨hp,hnp⟩:=ih ρ σ h
    obtain ⟨hq,hnq⟩:=jh ρ σ h
    refine ⟨?_,?_⟩
    · intro he
      by_cases ht:feval A ρ p
      · exact order_impR A P gp gq (hq (he ht))
      · exact order_impL A P gp gq (hnp ht)
    · intro hn
      have hp':feval A ρ p:=Classical.byContradiction (fun hnp=>hn (fun hp=>False.elim (hnp hp)))
      have hq':¬feval A ρ q:=fun hq=>hn (fun _=>hq)
      exact order_impFalse A P gp gq (hp hp') (hnq hq')
  | @all t p f ih=>
    intro ρ σ h
    rw [pure_dall A P,form_dallTerm A P]
    have hσ:∀j,TermGuard A P (σ j):=fun j=>numeral_guard A P (h j)
    obtain ⟨u,hu,_⟩:=numRel_total A P (teval A ρ t)
    have gt:TermGuard A P (formTermM A σ 0 t):=by rw [formTerm_zero];exact instantiated_guard A P ρ σ h t
    have gu:=numeral_guard A P hu
    have he:=normal_bound_order_eq A P ρ σ h t u hu
    refine ⟨?_,?_⟩
    · intro ht
      apply order_transfer_boundAll A P σ hσ u _ gu gt p he
      apply order_all A P σ hσ (teval A ρ t) u p hu
      intro x hx
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      exact ⟨w,hw,(ih (push x ρ) (push w σ) henv).1 (ht x hx)⟩
    · intro hn
      have hex:∃x,ltP A x (teval A ρ t)∧¬feval A (push x ρ) p:=by
        by_contra hh;apply hn;intro x hx
        exact Classical.byContradiction (fun hnx=>hh ⟨x,hx,hnx⟩)
      obtain ⟨x,hx,hf⟩:=hex
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      apply order_transfer_negAll A P σ hσ u _ gu gt p he
      exact genDallNegOrder A P (numeral_guard A P hw) gu (form_sub A P σ hσ 0 w p)
        (oldQuantOrder A P _ (lt_closed_proof A P hw hu hx))
        ((ih (push x ρ) (push w σ) henv).2 hf)
  | @ex t p f ih=>
    intro ρ σ h
    rw [pure_dex A P,form_dexTerm A P]
    have hσ:∀j,TermGuard A P (σ j):=fun j=>numeral_guard A P (h j)
    obtain ⟨u,hu,_⟩:=numRel_total A P (teval A ρ t)
    have gt:TermGuard A P (formTermM A σ 0 t):=by rw [formTerm_zero];exact instantiated_guard A P ρ σ h t
    have gu:=numeral_guard A P hu
    have he:=normal_bound_order_eq A P ρ σ h t u hu
    refine ⟨?_,?_⟩
    · rintro ⟨x,hx,hf⟩
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      apply order_transfer_boundEx A P σ hσ u _ gu gt p he
      exact genDexPosOrder A P (numeral_guard A P hw) gu (form_sub A P σ hσ 0 w p)
        (oldQuantOrder A P _ (lt_closed_proof A P hw hu hx))
        ((ih (push x ρ) (push w σ) henv).1 hf)
    · intro hn
      apply order_transfer_negEx A P σ hσ u _ gu gt p he
      apply order_negEx A P σ hσ (teval A ρ t) u p hu
      intro x hx
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      exact ⟨w,hw,(ih (push x ρ) (push w σ) henv).2 (fun hf=>hn ⟨x,hx,hf⟩)⟩

#print axioms all_order_proof
end ATG.PAResearch.L2781
