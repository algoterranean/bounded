import PureGuard2645
namespace ATG.PAResearch.L2653
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core ATG.PAResearch.L2645
open Arithmetic (feval push teval)
set_option maxHeartbeats 1500000

def standardEmbed (A:Arithmetic):Nat→A.α
  | 0=>A.zero
  | n+1=>A.succ (standardEmbed A n)

variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

include P in
theorem embed_add (m n:Nat):
    A.add (standardEmbed A m) (standardEmbed A n)=standardEmbed A (m+n):=by
  induction n with
  | zero=>exact (C).add0 _
  | succ n ih=>
    change A.add (standardEmbed A m) (A.succ (standardEmbed A n))=A.succ (standardEmbed A (m+n))
    rw [(C).addS,ih]

include P in
theorem embed_mul (m n:Nat):
    A.mul (standardEmbed A m) (standardEmbed A n)=standardEmbed A (m*n):=by
  induction n with
  | zero=>exact (C).mul0 _
  | succ n ih=>
    rw [show m*(n+1)=m*n+m from Nat.mul_succ m n]
    change A.mul (standardEmbed A m) (A.succ (standardEmbed A n))=standardEmbed A (m*n+m)
    rw [(C).mulS,ih,embed_add A P]

include P in
theorem embed_injective : Function.Injective (standardEmbed A):=by
  intro m n h
  induction m generalizing n with
  | zero=>
    cases n with
    | zero=>rfl
    | succ n=>exact False.elim ((C).noZero (standardEmbed A n) h.symm)
  | succ m ih=>
    cases n with
    | zero=>exact False.elim ((C).noZero (standardEmbed A m) h)
    | succ n=>exact congrArg Nat.succ (ih ((C).inj _ _ h))

include P in
theorem embed_lt (m n:Nat):
    ltP A (standardEmbed A m) (standardEmbed A n)↔m<n:=by
  induction n with
  | zero=>exact ⟨fun h=>False.elim (not_lt_zero A C _ h),fun h=>False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih=>
    change ltP A (standardEmbed A m) (A.succ (standardEmbed A n))↔_
    rw [lt_succ_cases A C,ih]
    constructor
    · rintro (h|h)
      · exact Nat.lt.step h
      · exact Nat.lt_succ_of_le (Nat.le_of_eq (embed_injective A P h))
    · intro h
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hi|he
      · exact Or.inl hi
      · exact Or.inr (congrArg (standardEmbed A) he)

include P in
theorem embed_le (m n:Nat):
    leP A (standardEmbed A m) (standardEmbed A n)↔m≤n:=by
  rw [←lt_succ_le A C]
  change ltP A (standardEmbed A m) (standardEmbed A (n+1))↔_
  rw [embed_lt A P,Nat.lt_succ_iff]

-- Every element below a standard numeral is itself standard.
include P in
theorem standard_initial_segment (n:Nat) (x:A.α) (h:ltP A x (standardEmbed A n)):
    ∃m:Nat,m<n∧x=standardEmbed A m:=by
  induction n with
  | zero=>exact False.elim (not_lt_zero A C _ h)
  | succ n ih=>
    rcases (lt_succ_cases A C _ _).mp h with hlt|he
    · obtain ⟨m,hm,hx⟩:=ih hlt
      exact ⟨m,Nat.lt.step hm,hx⟩
    · exact ⟨n,Nat.lt_succ_self _,he⟩

def standardEnv (ρ:Nat→Nat):A.Env := fun j=>standardEmbed A (ρ j)

theorem standardPush (ρ:Nat→Nat) (w:Nat):
    push (standardEmbed A w) (standardEnv A ρ)=standardEnv A (pushE w ρ):=by
  funext i;cases i <;> rfl

include P in
theorem term_embed (ρ:Nat→Nat) (t:PATerm):
    teval A (standardEnv A ρ) t=standardEmbed A (t.evalE ρ):=by
  induction t with
  | var n=>rfl
  | zero=>rfl
  | succ t ih=>exact congrArg A.succ ih
  | add s t ih js=>
    change A.add (teval A (standardEnv A ρ) s) (teval A (standardEnv A ρ) t)=_
    rw [ih,js,embed_add A P]
    rfl
  | mul s t ih js=>
    change A.mul (teval A (standardEnv A ρ) s) (teval A (standardEnv A ρ) t)=_
    rw [ih,js,embed_mul A P]
    rfl

-- Literal bounded formulas commute with the initial standard numeral
-- segment of each genuine PA model. No induction over arbitrary sets.
include P in
theorem literal_standard_absolute {f:DFormula} (hf:LiteralBounded f) (ρ:Nat→Nat):
    feval A (standardEnv A ρ) f↔f.evalE ρ:=by
  induction hf generalizing ρ with
  | eq s t=>
    change (teval A (standardEnv A ρ) s=teval A (standardEnv A ρ) t)↔s.evalE ρ=t.evalE ρ
    rw [term_embed A P,term_embed A P]
    exact ⟨fun h=>embed_injective A P h,fun h=>congrArg (standardEmbed A) h⟩
  | lt s t=>
    rw [dlt_eval_pure,dlt_evalE,term_embed A P,term_embed A P,embed_lt A P]
  | le s t=>
    rw [dle_eval_pure,dle_evalE,term_embed A P,term_embed A P,embed_le A P]
  | neg p ih=>exact not_congr (ih ρ)
  | imp p q ih jh=>exact imp_congr (ih ρ) (jh ρ)
  | and p q ih jh=>
    rw [Arithmetic.dand_eval,dand_evalE,ih,jh]
  | or p q ih jh=>
    rw [Arithmetic.dor_eval,dor_evalE,ih,jh]
  | all t p ih=>
    rw [pure_dall A P,dallBelow_evalE,term_embed A P]
    constructor
    · intro h n hn
      have hh:=h (standardEmbed A n) ((embed_lt A P _ _).mpr hn)
      rw [standardPush A] at hh
      exact (ih (pushE n ρ)).mp hh
    · intro h x hx
      obtain ⟨n,hn,rfl⟩:=standard_initial_segment A P _ x hx
      rw [standardPush A]
      exact (ih (pushE n ρ)).mpr (h n hn)
  | ex t p ih=>
    rw [pure_dex A P,dexBelow_evalE,term_embed A P]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨n,hn,rfl⟩:=standard_initial_segment A P _ x hx
      rw [standardPush A] at h
      exact ⟨n,hn,(ih (pushE n ρ)).mp h⟩
    · rintro ⟨n,hn,h⟩
      refine ⟨standardEmbed A n,(embed_lt A P _ _).mpr hn,?_⟩
      rw [standardPush A]
      exact (ih (pushE n ρ)).mpr h

-- True standard Σ1 formulas are true on the corresponding standard
-- numeral parameters in every genuine PA model.
include P in
theorem sigma_standard_upward {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f) (ρ:Nat→Nat)
    (h:feval StandardNat ρ f):
    feval A (standardEnv A ρ) f:=by
  obtain ⟨w,hw⟩:=s.exact StandardNat StandardNat_PA ρ |>.mp h
  apply (s.exact A P _).mpr
  refine ⟨standardEmbed A w,?_⟩
  rw [standardPush A]
  exact (literal_standard_absolute A P (normalizeBounded s.bounded) (pushE w ρ)).mpr
    ((standard_formula_eval _ _).mp hw)

theorem graphEnv_standard (B K:Nat):
    standardEnv A (graphEnv StandardNat B K)=
      graphEnv A (standardEmbed A B) (standardEmbed A K):=by
  funext i;cases i <;> rfl

-- A genuine coverage predicate with a positive Sigma1 certificate can
-- fail globally in a PA model only at a nonstandard finite-roster size,
-- if each standard size has standard coverage.
include P in
theorem coverage_gap_nonstandard {c:DFormula} (sc:ATG.PAResearch.L2621.Sigma c)
    (hs:∀K:Nat,∃B:Nat,feval StandardNat (graphEnv StandardNat B K) c)
    (hfail:¬∀K:A.α,∃B:A.α,feval A (graphEnv A B K) c):
    ∃K:A.α,(∀n:Nat,K≠standardEmbed A n)∧∀B:A.α,¬feval A (graphEnv A B K) c:=by
  classical
  have hex:∃K:A.α,∀B:A.α,¬feval A (graphEnv A B K) c:=by
    by_cases h:∃K:A.α,∀B:A.α,¬feval A (graphEnv A B K) c
    · exact h
    · exfalso
      apply hfail
      intro K
      by_cases he:∃B:A.α,feval A (graphEnv A B K) c
      · exact he
      · exact False.elim (h ⟨K,fun B hb=>he ⟨B,hb⟩⟩)
  obtain ⟨K,hK⟩:=hex
  refine ⟨K,?_,hK⟩
  intro n he
  subst K
  obtain ⟨B,hB⟩:=hs n
  have hM:=sigma_standard_upward A P sc (graphEnv StandardNat B n) hB
  rw [graphEnv_standard A B n] at hM
  exact hK (standardEmbed A B) hM

#print axioms embed_injective
#print axioms embed_lt
#print axioms standard_initial_segment
#print axioms literal_standard_absolute
#print axioms sigma_standard_upward
#print axioms coverage_gap_nonstandard
end ATG.PAResearch.L2653
