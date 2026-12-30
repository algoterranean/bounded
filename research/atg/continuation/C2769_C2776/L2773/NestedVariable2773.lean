import GeneralSynthesis2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000

-- Genuine nested bounded fragment with variable bounds. Each bound
-- becomes a numeral code after the current free environment is substituted.
-- General term bounds need equality-transport schema, a separate extension.
inductive BVar:DFormula→Type
| atom (s t:PATerm):BVar (.eq s t)
| neg {p}:BVar p→BVar (.neg p)
| imp {p q}:BVar p→BVar q→BVar (.imp p q)
| all (i:Nat){p}:BVar p→BVar (dallBelow (.var i) p)
| ex (i:Nat){p}:BVar p→BVar (dexBelow (.var i) p)

variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem formTerm_zero (σ:A.Env)(t:PATerm):formTermM A σ 0 t=instantiatedCodeM A σ t:=by
  induction t with
  | var i=>simp [formTermM,instantiatedCodeM]
  | zero=>rfl
  | succ t ih=>exact congrArg (succCodeM A) ih
  | add s t ih jh=>exact congrArg₂ (addCodeM A) ih jh
  | mul s t ih jh=>exact congrArg₂ (mulCodeM A) ih jh

include P in
theorem form_dex (σ:A.Env)(i:Nat)(p:DFormula):
    formM A σ 0 (dexBelow (.var i) p)=boundedExM A (σ i) (formM A σ 1 p):=by
  simp [dexBelow,dlt,dand,liftT,formM,formTermM,boundedExM,ltBodyM,Nat.add_assoc]
  change _ = _
  rw [show varCodeM A (numM A 1)=numM A 5 from mul_one A (core_of_literal_PA A P) _,
    show varCodeM A (numM A 0)=A.zero from (core_of_literal_PA A P).mul0 _]
include P in
theorem form_dall (σ:A.Env)(i:Nat)(p:DFormula):
    formM A σ 0 (dallBelow (.var i) p)=boundedAllM A (σ i) (formM A σ 1 p):=by
  unfold dallBelow
  change negM A (formM A σ 0 (dexBelow (.var i) (.neg p)))=_
  rw [form_dex A P]
  rfl

theorem atomicOld {c:A.α}(h:EqProvRel A P c):GeneralProvRel A P c:=
  witnessProv_embeds A P (prop_to_witness A P (eqProv_embeds A P h))

theorem all_nested_proof {p:DFormula}(f:BVar p):∀ρ σ:A.Env,
    (∀i,NumRel A P (ρ i) (σ i))→
    (feval A ρ p→GeneralProvRel A P (formM A σ 0 p))∧
    (¬feval A ρ p→GeneralProvRel A P (negM A (formM A σ 0 p))):=by
  classical
  induction f with
  | atom s t=>
    intro ρ σ h
    change ((teval A ρ s=teval A ρ t)→GeneralProvRel A P (eqCodeM A (formTermM A σ 0 s) (formTermM A σ 0 t)))∧
      ((teval A ρ s≠teval A ρ t)→GeneralProvRel A P (negM A (eqCodeM A (formTermM A σ 0 s) (formTermM A σ 0 t))))
    rw [formTerm_zero,formTerm_zero]
    exact ⟨fun he=>atomicOld A P (instantiated_eq_true A P ρ σ h s t he),
      fun he=>atomicOld A P (instantiated_eq_false A P ρ σ h s t he)⟩
  | @neg p f ih=>
    intro ρ σ h
    obtain ⟨hpos,hneg⟩:=ih ρ σ h
    exact ⟨hneg,fun hn=>general_dni A P (formGuard A P σ (fun i=>numeral_guard A P (h i)) p)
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
      · exact general_impR A P gp gq (hq (he ht))
      · exact general_impL A P gp gq (hnp ht)
    · intro hn
      have hp':feval A ρ p:=Classical.byContradiction (fun hnp=>hn (fun hp=>False.elim (hnp hp)))
      have hq':¬feval A ρ q:=fun hq=>hn (fun _=>hq)
      exact general_impFalse A P gp gq (hp hp') (hnq hq')
  | @all i p f ih=>
    intro ρ σ h
    rw [pure_dall A P,form_dall A P]
    have hσ:∀j,TermGuard A P (σ j):=fun j=>numeral_guard A P (h j)
    refine ⟨?_,?_⟩
    · intro ht
      apply general_all A P σ hσ (ρ i) (σ i) p (h i)
      intro x hx
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      exact ⟨w,hw,(ih (push x ρ) (push w σ) henv).1 (ht x hx)⟩
    · intro hn
      have hex:∃x,ltP A x (ρ i)∧¬feval A (push x ρ) p:=by
        by_contra hh;apply hn;intro x hx
        exact Classical.byContradiction (fun hnx=>hh ⟨x,hx,hnx⟩)
      obtain ⟨x,hx,hf⟩:=hex
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      exact genDallNeg A P (numeral_guard A P hw) (hσ i) (form_sub A P σ hσ 0 w p)
        (oldQuant A P _ (lt_closed_proof A P hw (h i) hx))
        ((ih (push x ρ) (push w σ) henv).2 hf)
  | @ex i p f ih=>
    intro ρ σ h
    rw [pure_dex A P,form_dex A P]
    have hσ:∀j,TermGuard A P (σ j):=fun j=>numeral_guard A P (h j)
    refine ⟨?_,?_⟩
    · rintro ⟨x,hx,hf⟩
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      exact genDexPos A P (numeral_guard A P hw) (hσ i) (form_sub A P σ hσ 0 w p)
        (oldQuant A P _ (lt_closed_proof A P hw (h i) hx))
        ((ih (push x ρ) (push w σ) henv).1 hf)
    · intro hn
      apply general_negEx A P σ hσ (ρ i) (σ i) p (h i)
      intro x hx
      obtain ⟨w,hw,_⟩:=numRel_total A P x
      have henv:∀j,NumRel A P (push x ρ j) (push w σ j):=by
        intro j;cases j with
        | zero=>exact hw
        | succ j=>exact h j
      exact ⟨w,hw,(ih (push x ρ) (push w σ) henv).2 (fun hf=>hn ⟨x,hx,hf⟩)⟩

#print axioms form_dex
#print axioms form_dall
#print axioms all_nested_proof
end ATG.PAResearch.L2773
