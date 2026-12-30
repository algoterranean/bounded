import BadGraph2581
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Free slots: z,e,d. Actual historical Bad checker, output fixed to one.
def failureMap : TS
  | 0=>.succ .zero
  | 1=>.var 1
  | 2=>.var 2
  | _=>.var 0
def failureD : DFormula := substF failureMap badD

def pairEnv (e d:A.α):A.Env
  | 0=>e
  | _=>d

theorem failure_eval (z e d:A.α):
  feval E (push z (pairEnv A e d)) failureD ↔ NumericBad A P e d z := by
  unfold failureD
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push z (pairEnv A e d)) failureMap=badEnv A (oneA A) e d z:=by
    funext i;rcases i with _|_|_|i <;> rfl
  rw [he,badD_eval A P]
  constructor
  · intro h
    exact (boolRel_one A P _ _ h).mp rfl
  · intro h; exact Or.inl ⟨h,rfl⟩

-- Free z,e,d; x binder. No failure strictly before z.
def prefixD : DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var (i+1)) failureD))

theorem prefix_eval (z e d:A.α):
    feval E (push z (pairEnv A e d)) prefixD ↔
    ∀x,ltP A x z→¬NumericBad A P e d x := by
  unfold prefixD
  rw [Arithmetic.dallBelow_eval E H]
  have he (x:A.α):Arithmetic.envT E (push x (push z (pairEnv A e d)))
       (fun i=>if i=0 then .var 0 else .var (i+1))=push x (pairEnv A e d):=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hbad
    have h0:=h x hx
    change ¬feval E _ (substF _ failureD) at h0
    rw [Arithmetic.substF_eval,he] at h0
    exact h0 ((failure_eval A P x e d).mpr hbad)
  · intro h x hx
    change ¬feval E _ (substF _ failureD)
    rw [Arithmetic.substF_eval,he]
    intro hx0
    exact h x hx ((failure_eval A P x e d).mp hx0)

def firstFailureD : DFormula := dand failureD prefixD

theorem firstFailure_eval (z e d:A.α):
    feval E (push z (pairEnv A e d)) firstFailureD ↔
      NumericBad A P e d z∧∀x,ltP A x z→¬NumericBad A P e d x := by
  unfold firstFailureD
  rw [Arithmetic.dand_eval,failure_eval A P,prefix_eval A P]

-- Literal full PA induction, not external well-ordering of the carrier.
theorem least_failure (e d:A.α) (hf:∃z,NumericBad A P e d z):
    ∃z,feval E (push z (pairEnv A e d)) firstFailureD := by
  classical
  by_contra h
  have hb:feval E (push A.zero (pairEnv A e d)) prefixD :=
    (prefix_eval A P _ _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
  have hs (k:A.α) (hk:feval E (push k (pairEnv A e d)) prefixD):
      feval E (push (A.succ k) (pairEnv A e d)) prefixD := by
    apply (prefix_eval A P _ _ _).mpr
    intro x hx
    rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
    · exact (prefix_eval A P _ _ _).mp hk x hlt
    · subst x
      intro hbad
      exact h ⟨k,(firstFailure_eval A P _ _ _).mpr ⟨hbad,(prefix_eval A P _ _ _).mp hk⟩⟩
  obtain ⟨z,hz⟩:=hf
  have hprefix:=expanded_induction A C0 prefixD (pairEnv A e d) hb hs (A.succ z)
  exact (prefix_eval A P _ _ _).mp hprefix z (lt_self_succ A C0 _) hz

theorem firstFailure_unique (e d x y:A.α)
    (hx:feval E (push x (pairEnv A e d)) firstFailureD)
    (hy:feval E (push y (pairEnv A e d)) firstFailureD):x=y := by
  obtain ⟨hx0,hx1⟩:=(firstFailure_eval A P _ _ _).mp hx
  obtain ⟨hy0,hy1⟩:=(firstFailure_eval A P _ _ _).mp hy
  by_contra hne
  have hxy: ¬ltP A x y := fun h=>hy1 x h hx0
  have hyx: ¬ltP A y x := fun h=>hx1 y h hy0
  exact hne (le_antisymm A C0 _ _ (not_lt_le A C0 _ _ hyx) (not_lt_le A C0 _ _ hxy))

theorem negative_iff_least_total (ρ:A.Env):
  ¬feval A ρ PA_TDec ↔
    ∀e d,leP A (oneA A) d→∃z,feval E (push z (pairEnv A e d)) firstFailureD∧
      ∀w,feval E (push w (pairEnv A e d)) firstFailureD→w=z := by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  constructor
  · intro h e d hd
    have he:∃z,NumericBad A P e d z := Classical.byContradiction (fun hn=>
      h ⟨e,d,hd,fun z hz=>hn ⟨z,hz⟩⟩)
    obtain ⟨z,hz⟩:=least_failure A P e d he
    exact ⟨z,hz,fun w hw=>firstFailure_unique A P _ _ _ _ hw hz⟩
  · rintro h ⟨e,d,hd,hsol⟩
    obtain ⟨z,hz,_⟩:=h e d hd
    exact hsol z ((firstFailure_eval A P _ _ _).mp hz).1

#print axioms failure_eval
#print axioms prefix_eval
#print axioms firstFailure_eval
#print axioms least_failure
#print axioms firstFailure_unique
#print axioms negative_iff_least_total
end ATG.PAResearch.L2589
