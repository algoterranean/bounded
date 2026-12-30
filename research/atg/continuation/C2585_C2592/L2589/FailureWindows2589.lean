import FirstFailure2589
import FiniteChoice2533
namespace ATG.PAResearch.L2589
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

-- Free z,d,e. Guard zero degree, and collect all positive-degree failures.
def degreeGuardD : DFormula :=
  .imp (dle (.succ .zero) (.var 1))
    (substF (fun i=>if i=0 then .var 0 else if i=1 then .var 2 else .var 1) failureD)

theorem degreeGuard_eval (z d e:A.α) :
  feval A (push z (push d (fun _=>e))) degreeGuardD ↔
    (leP A (oneA A) d→NumericBad A P e d z) := by
  rw [←feval_expanded A C0]
  unfold degreeGuardD
  change (feval E _ (dle _ _)→feval E _ (substF _ failureD))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.substF_eval]
  have he:Arithmetic.envT E (push z (push d (fun _=>e)))
      (fun i=>if i=0 then .var 0 else if i=1 then .var 2 else .var 1)=push z (pairEnv A e d) := by
    -- Failure formula only accesses slots 0,1,2, but pairEnv defaults to d.
    funext i; rcases i with _|_|_|i <;> rfl
  have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
  exact imp_congr Iff.rfl hf

-- Free B,e,K; for every d<K with positive degree there is a failure z<B.
def rowWindowD : DFormula :=
  dallBelow (.var 2) (.imp (dle (.succ .zero) (.var 0)) (.ex
    (dand (dlt (.var 0) (.var 2))
      (substF (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1) failureD))))

theorem rowWindow_eval (B e K:A.α):
    feval A (push B (push e (fun _=>K))) rowWindowD ↔
      ∀d,ltP A d K→leP A (oneA A) d→∃z,ltP A z B∧NumericBad A P e d z := by
  rw [←feval_expanded A C0]
  unfold rowWindowD
  rw [Arithmetic.dallBelow_eval E H]
  constructor
  · intro h d hd hpos
    have hm:=h d hd
    change feval E _ (dle _ _)→∃z,feval E _ (dand _ _) at hm
    rw [Arithmetic.dle_eval E H] at hm
    obtain ⟨z,hz⟩:=hm hpos
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval] at hz
    have he:Arithmetic.envT E (push z (push d (push B (push e (fun _=>K)))))
        (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1)=push z (pairEnv A e d):=by
      funext i;rcases i with _|_|i <;> rfl
    have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
    exact ⟨z,hz.1,hf.mp hz.2⟩
  · intro h d hd
    change feval E _ (dle _ _)→∃z,feval E _ (dand _ _)
    rw [Arithmetic.dle_eval E H]
    intro hpos
    obtain ⟨z,hz,hbad⟩:=h d hd hpos
    refine ⟨z,?_⟩
    rw [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
    have he:Arithmetic.envT E (push z (push d (push B (push e (fun _=>K)))))
        (fun i=>if i=0 then .var 0 else if i=1 then .var 3 else .var 1)=push z (pairEnv A e d):=by
      funext i;rcases i with _|_|i <;> rfl
    have hf:=(Iff.of_eq (congrArg (fun ρ:Arithmetic.Env E=>feval E ρ failureD) he)).trans (failure_eval A P z e d)
    exact ⟨hz,hf.mpr hbad⟩

-- Actual PA collection produces a bound uniform over a possibly nonstandard rectangle.
theorem all_failures_window (hf:∀e d,leP A (oneA A) d→∃z,NumericBad A P e d z) (K:A.α):
    ∃B,∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→
      ∃z,ltP A z B∧NumericBad A P e d z := by
  have hrow(e:A.α):∃B,feval A (push B (push e (fun _=>K))) rowWindowD := by
    have hd:∀d,ltP A d K→∃z,feval A (push z (push d (fun _=>e))) degreeGuardD := by
      intro d _
      by_cases hp:leP A (oneA A) d
      · obtain ⟨z,hz⟩:=hf e d hp
        exact ⟨z,(degreeGuard_eval A P _ _ _).mpr (fun _=>hz)⟩
      · exact ⟨A.zero,(degreeGuard_eval A P _ _ _).mpr (fun h=>False.elim (hp h))⟩
    obtain ⟨a,b,hab⟩:=actual_PA_collect A P degreeGuardD (fun _=>e) K hd
    refine ⟨A.succ a,(rowWindow_eval A P _ _ _).mpr ?_⟩
    intro d hdk hp
    refine ⟨beta E a b d,?_,(degreeGuard_eval A P _ _ _).mp (hab d hdk) hp⟩
    exact (lt_succ_le A C0 _ _).mpr (beta_residue_bounded A C0 _ _ _)
  obtain ⟨a,b,hab⟩:=actual_PA_collect A P rowWindowD (fun _=>K) K (fun e _=>hrow e)
  refine ⟨A.succ a,?_⟩
  intro e d hek hdk hp
  obtain ⟨z,hz,hbad⟩:=(rowWindow_eval A P _ _ _).mp (hab e hek) d hdk hp
  exact ⟨z,lt_trans A C0 _ _ _ hz ((lt_succ_le A C0 _ _).mpr (beta_residue_bounded A C0 _ _ _)),hbad⟩

theorem negative_iff_uniform_windows (ρ:A.Env):
    ¬feval A ρ PA_TDec ↔
      ∀K,∃B,∀e d,ltP A e K→ltP A d K→leP A (oneA A) d→
        ∃z,ltP A z B∧NumericBad A P e d z := by
  rw [numericD_exact A P,numericD_no_separate_valid A P]
  constructor
  · intro h
    exact all_failures_window A P (fun e d hd=>Classical.byContradiction
      (fun hn=>h ⟨e,d,hd,fun z hz=>hn ⟨z,hz⟩⟩))
  · rintro h ⟨e,d,hd,hsol⟩
    let K:=A.succ (A.add e d)
    obtain ⟨B,hB⟩:=h K
    have he:ltP A e K := (lt_succ_le A C0 _ _).mpr (add_ge_left A _ _)
    have hdd:ltP A d K := (lt_succ_le A C0 _ _).mpr (add_ge_right A C0 _ _)
    obtain ⟨z,_,hz⟩:=hB e d he hdd hd
    exact hsol z hz

#print axioms degreeGuard_eval
#print axioms rowWindow_eval
#print axioms all_failures_window
#print axioms negative_iff_uniform_windows
end ATG.PAResearch.L2589
