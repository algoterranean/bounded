import PaidEval2597
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- General paid finite guard, with sole free input x and all other slots zero.
def Violates (f:DFormula) (x:A.α):Prop :=
  feval A (push x (fun _=>A.zero)) f
def NoViolation (f:DFormula):Prop := ∀x,¬Violates A f x
def guardD (f:DFormula):DFormula :=
  dexBelow (.var 0) (substF (fun i=>if i=0 then .var 0 else .zero) f)
def guardedWindowD (f:DFormula):DFormula := dor windowD (guardD f)
def prefD (g:DFormula):DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var 2) g))
def minD (g:DFormula):DFormula := dand g (prefD g)

def paidGuard {f} (p:Paid f):Paid (guardD f):=.ex _ (.subst _ p)
def paidGuarded {f} (p:Paid f):Paid (guardedWindowD f):=.or paidWindow (paidGuard p)
def paidMin {g} (p:Paid g):Paid (minD g):=.and p (.all _ (.neg (.subst _ p)))

include P in
theorem guard_eval (f:DFormula) (B K:A.α):
    feval A (windowEnv A B K) (guardD f)↔∃x,ltP A x B∧Violates A f x := by
  rw [←feval_expanded A C0]
  unfold guardD
  rw [Arithmetic.dexBelow_eval E H]
  have hs (x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .zero)=push x (fun _=>A.zero):=by
    funext i;cases i <;> rfl
  have hx (x:A.α):feval E (push x (windowEnv A B K))
      (substF (fun i=>if i=0 then .var 0 else .zero) f)↔Violates A f x:=by
    rw [Arithmetic.substF_eval,hs,feval_expanded A C0]
    rfl
  constructor
  · rintro ⟨x,hlt,hf⟩;exact ⟨x,hlt,(hx x).mp hf⟩
  · rintro ⟨x,hlt,hf⟩;exact ⟨x,hlt,(hx x).mpr hf⟩

theorem guarded_eval (f:DFormula) (B K:A.α):
    feval A (windowEnv A B K) (guardedWindowD f)↔
      Covers A P K B∨∃x,ltP A x B∧Violates A f x := by
  unfold guardedWindowD
  rw [Arithmetic.dor_eval,guard_eval A P,←feval_expanded A C0 (windowEnv A B K) windowD,window_eval A P]

theorem pref_eval (g:DFormula) (B K:A.α):
    feval E (windowEnv A B K) (prefD g)↔
      ∀x,ltP A x B→¬feval E (windowEnv A x K) g := by
  unfold prefD
  rw [Arithmetic.dallBelow_eval E H]
  have he(x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hc
    have h0:=h x hx
    change ¬feval E _ (substF _ g) at h0
    rw [Arithmetic.substF_eval,he] at h0
    exact h0 hc
  · intro h x hx
    change ¬feval E _ (substF _ g)
    rw [Arithmetic.substF_eval,he]
    exact h x hx

theorem min_eval (g:DFormula) (B K:A.α):
    feval A (windowEnv A B K) (minD g)↔
      feval E (windowEnv A B K) g∧∀x,ltP A x B→¬feval E (windowEnv A x K) g := by
  rw [←feval_expanded A C0]
  unfold minD
  rw [Arithmetic.dand_eval,pref_eval A P]

include P in
theorem min_total (g:DFormula) (K:A.α) (hf:∃B,feval A (windowEnv A B K) g):
    ∃B,feval A (windowEnv A B K) (minD g)∧∀w,feval A (windowEnv A w K) (minD g)→w=B := by
  classical
  have he:∃B,feval A (windowEnv A B K) (minD g) := by
    by_contra hn
    have hb:feval E (windowEnv A A.zero K) (prefD g) :=
      (pref_eval A P _ _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
    have hs (k:A.α) (hk:feval E (windowEnv A k K) (prefD g)):
        feval E (windowEnv A (A.succ k) K) (prefD g) := by
      apply (pref_eval A P _ _ _).mpr
      intro x hx
      rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
      · exact (pref_eval A P _ _ _).mp hk x hlt
      · subst x
        intro hc
        exact hn ⟨k,(min_eval A P _ _ _).mpr ⟨hc,(pref_eval A P _ _ _).mp hk⟩⟩
    obtain ⟨B,hB⟩:=hf
    have hpre:=expanded_induction A C0 (prefD g) (fun _=>K) hb hs (A.succ B)
    exact (pref_eval A P _ _ _).mp hpre B (lt_self_succ A C0 _)
      ((feval_expanded A C0 _ _).mpr hB)
  obtain ⟨B,hB⟩:=he
  refine ⟨B,hB,?_⟩
  intro w hw
  obtain ⟨hc,hp⟩:=(min_eval A P _ _ _).mp hB
  obtain ⟨hc',hp'⟩:=(min_eval A P _ _ _).mp hw
  exact ATG.PAResearch.L2525.le_antisymm A C0 _ _ (not_lt_le A C0 _ _ (fun h=>hp' B h hc))
    (not_lt_le A C0 _ _ (fun h=>hp w h hc'))

def GuardPositive (f:DFormula):Prop :=
  ∃M:Arithmetic.{0},ModelsPA M∧NoViolation M f∧∃ρ:M.Env,feval M ρ PA_TDec

-- A true universal assertion over an actual paid predicate does not overcome
-- the repaired escape premise. Otherwise bare PA can totalize finite search
-- by dovetailing bounded guard violations with candidate failure coverage.
theorem paid_escape_guard_positive {f:DFormula} (p:Paid f)
    (hstd:NoViolation StandardNat f) (h:PaidEscape):
    GuardPositive f := by
  classical
  by_contra hn
  have ht:ModelTotal (minD (guardedWindowD f)) := by
    intro M PM K
    apply min_total M PM
    by_cases hviol:∃x,Violates M f x
    · obtain ⟨x,hx⟩:=hviol
      exact ⟨M.succ x,(guarded_eval M PM _ _ _).mpr (Or.inr
        ⟨x,lt_self_succ M (core_of_literal_PA M PM) _,hx⟩)⟩
    · have hnot:¬feval M (fun _=>M.zero) PA_TDec:=fun hp=>
        hn ⟨M,PM,fun x hx=>hviol ⟨x,hx⟩,_,hp⟩
      obtain ⟨B,hB⟩:=(negative_iff_uniform_windows M PM _).mp hnot K
      exact ⟨B,(guarded_eval M PM _ _ _).mpr (Or.inl hB)⟩
  obtain ⟨K,B,e,d,hg,he,hd,hpos,hs⟩:=h _ ⟨paidMin (paidGuarded p)⟩ ht
  have hm:=((min_eval StandardNat StandardNat_PA _ _ _).mp hg).1
  have hv:feval StandardNat (windowEnv StandardNat B K) (guardedWindowD f):=
    (feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA) _ _).mp hm
  have hc:Covers StandardNat StandardNat_PA K B:=by
    rcases (guarded_eval StandardNat StandardNat_PA _ _ _).mp hv with hcov|⟨x,_,hx⟩
    · exact hcov
    · exact False.elim (hstd x hx)
  exact ((standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩) hc

#print axioms paidMin
#print axioms guard_eval
#print axioms guarded_eval
#print axioms min_eval
#print axioms min_total
#print axioms paid_escape_guard_positive
end ATG.PAResearch.L2597
