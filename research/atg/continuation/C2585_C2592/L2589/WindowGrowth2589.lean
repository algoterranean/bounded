import FailureWindows2589
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def Covers (K B:A.α):Prop :=
  ∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→∃z,ltP A z B∧NumericBad A P e d z

def windowEnv (B K:A.α):A.Env := push B (fun _=>K)
-- Free B,K. Collect every code row below K.
def windowD : DFormula :=
  dallBelow (.var 1) (substF (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var 2) rowWindowD)

theorem window_eval (B K:A.α):
    feval E (windowEnv A B K) windowD ↔ Covers A P K B := by
  unfold windowD Covers
  rw [Arithmetic.dallBelow_eval E H]
  have he (e:A.α):Arithmetic.envT E (push e (windowEnv A B K))
      (fun i=>if i=0 then .var 1 else if i=1 then .var 0 else .var 2)=push B (push e (fun _=>K)):=by
    funext i;rcases i with _|_|i <;> rfl
  constructor
  · intro h e d heK hdK hpos
    have ht:=h e heK
    rw [Arithmetic.substF_eval,he,feval_expanded A C0,rowWindow_eval A P] at ht
    exact ht d hdK hpos
  · intro h e heK
    rw [Arithmetic.substF_eval,he,feval_expanded A C0,rowWindow_eval A P]
    exact fun d hd hp=>h e d heK hd hp

def windowPrefixD : DFormula :=
  dallBelow (.var 0) (.neg (substF (fun i=>if i=0 then .var 0 else .var 2) windowD))

theorem windowPrefix_eval (B K:A.α):
    feval E (windowEnv A B K) windowPrefixD↔∀x,ltP A x B→¬Covers A P K x := by
  unfold windowPrefixD
  rw [Arithmetic.dallBelow_eval E H]
  have he(x:A.α):Arithmetic.envT E (push x (windowEnv A B K))
      (fun i=>if i=0 then .var 0 else .var 2)=windowEnv A x K:=by
    funext i;cases i <;> rfl
  constructor
  · intro h x hx hc
    have h0:=h x hx
    change ¬feval E _ (substF _ windowD) at h0
    rw [Arithmetic.substF_eval,he,window_eval A P] at h0
    exact h0 hc
  · intro h x hx
    change ¬feval E _ (substF _ windowD)
    rw [Arithmetic.substF_eval,he,window_eval A P]
    exact h x hx

def leastWindowD : DFormula := dand windowD windowPrefixD

theorem leastWindow_eval (B K:A.α):
    feval A (windowEnv A B K) leastWindowD ↔
      Covers A P K B ∧∀x,ltP A x B→¬Covers A P K x := by
  rw [←feval_expanded A C0]
  unfold leastWindowD
  rw [Arithmetic.dand_eval,window_eval A P,windowPrefix_eval A P]

theorem leastWindow_total (K:A.α) (hf:∃B,Covers A P K B):
    ∃B,feval A (windowEnv A B K) leastWindowD∧
      ∀w,feval A (windowEnv A w K) leastWindowD→w=B := by
  classical
  have he:∃B,feval A (windowEnv A B K) leastWindowD := by
    by_contra hn
    have hb:feval E (windowEnv A A.zero K) windowPrefixD :=
      (windowPrefix_eval A P _ _).mpr (fun x hx=>False.elim (not_lt_zero A C0 _ hx))
    have hs (k:A.α) (hk:feval E (windowEnv A k K) windowPrefixD):
        feval E (windowEnv A (A.succ k) K) windowPrefixD := by
      apply (windowPrefix_eval A P _ _).mpr
      intro x hx
      rcases (lt_succ_cases A C0 _ _).mp hx with hlt|heq
      · exact (windowPrefix_eval A P _ _).mp hk x hlt
      · subst x
        intro hc
        exact hn ⟨k,(leastWindow_eval A P _ _).mpr ⟨hc,(windowPrefix_eval A P _ _).mp hk⟩⟩
    obtain ⟨B,hB⟩:=hf
    have hpre:=expanded_induction A C0 windowPrefixD (fun _=>K) hb hs (A.succ B)
    exact (windowPrefix_eval A P _ _).mp hpre B (lt_self_succ A C0 _) hB
  obtain ⟨B,hB⟩:=he
  refine ⟨B,hB,?_⟩
  intro w hw
  obtain ⟨hc,hp⟩:=(leastWindow_eval A P _ _).mp hB
  obtain ⟨hc',hp'⟩:=(leastWindow_eval A P _ _).mp hw
  exact ATG.PAResearch.L2525.le_antisymm A C0 _ _ (not_lt_le A C0 _ _ (fun h=>hp' B h hc))
    (not_lt_le A C0 _ _ (fun h=>hp w h hc'))

include P in
theorem negative_iff_leastWindow_total (ρ:A.Env):
    ¬feval A ρ PA_TDec ↔
      ∀K,∃B,feval A (windowEnv A B K) leastWindowD∧
        ∀w,feval A (windowEnv A w K) leastWindowD→w=B := by
  rw [negative_iff_uniform_windows A P]
  constructor
  · intro h K; exact leastWindow_total A P K (h K)
  · intro h K
    obtain ⟨B,hB,_⟩:=h K
    exact ⟨B,((leastWindow_eval A P _ _).mp hB).1⟩

-- The graph is literal pure-arithmetic syntax, total and unique in every PA model.
def ModelTotal (f:DFormula):Prop :=
  ∀ (M:Arithmetic.{0}),ModelsPA M→∀K,∃B,feval M (windowEnv M B K) f∧
    ∀w,feval M (windowEnv M w K) f→w=B

def PositivePA : Prop := ∃ M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec

theorem no_positive_iff_model_total :
    ¬PositivePA ↔ ModelTotal leastWindowD := by
  constructor
  · intro h M PM K
    have hn:¬feval M (fun _=>M.zero) PA_TDec:=fun hp=>h ⟨M,PM,_,hp⟩
    exact (negative_iff_leastWindow_total M PM _).mp hn K
  · rintro h ⟨M,PM,ρ,hρ⟩
    exact (negative_iff_leastWindow_total M PM ρ).mpr (h M PM) hρ

-- Growth criterion in any fixed standard-carrier PA model, with no all-model
-- correctness premise on the candidate bound: only totality and standard coverage.
theorem positive_of_window_escape (S:Arithmetic.{0}) (PS:ModelsPA S)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval S (windowEnv S B K) f∧¬Covers S PS K B):
    PositivePA := by
  classical
  by_contra h
  have ht:ModelTotal leastWindowD:=(no_positive_iff_model_total).mp h
  obtain ⟨K,B,hg,hnot⟩:=escape leastWindowD ht
  exact hnot ((leastWindow_eval S PS _ _).mp hg).1

#print axioms window_eval
#print axioms windowPrefix_eval
#print axioms leastWindow_eval
#print axioms leastWindow_total
#print axioms negative_iff_leastWindow_total
#print axioms no_positive_iff_model_total
#print axioms positive_of_window_escape
end ATG.PAResearch.L2589
