import GuardedModuloCompilerDecision
import GuardedAdviceUniversal
import PaperIIIV0Mod
import PaperIIINativeOnly

/-! Literal terminal countermodels over the full fixed-prime-power modular
anchor and all true pure bounded universal matrices. -/
namespace ATG.GuardedModuloCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel ATG.GuardedAdviceModClosure ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceTerminalPullback ATG.GuardedAdvicePrograms ATG.GuardedAdviceUniversal
open PaperI.ActualDecisionSyntax
open ATGPaperIIIModTheory ATGPaperIIIModEntail ATGPaperIIIV0Mod ATGPaperIIINativeOnly
noncomputable section

theorem actual_primePower (G : AdviceSeed) (hm : 0<G.m) (e : Nat) (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (MOD (G.m^(e+1))) := by
  exact ((primePower_guarded_iff_V0 (hull G) (fun _=>True) G.m e hm
    (actual_satisfies_V0 G)).mpr (fun n _ s=>actual_MOD G hm n s)) n trivial s

theorem actual_nativePrimePower (G : AdviceSeed) (hm : 0<G.m) (e : Nat)
    (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (nativeOnly (G.m^(e+1))) :=
  (nativeOnly_iff _ (actual_satisfies_V0 G) _ (Nat.pow_pos hm) n s).mpr (actual_primePower G hm e n s)

/-- Actual common countermodel of the literal clock-free and clocked native
SAT decision sentences, every fixed positive prime-power axiom in residue
or native full-prefix form, and all true bounded universal matrices. The
fixed resource cap is still explicit; this does not yet quantify over every
subpower time graph. -/
theorem actual_anchor_terminal_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (C A B L : Nat) (hA : 1≤A) (hAB : A<B) (hBL : B<L) (H : Nat→Nat)
    (hH : ∀ t,1≤t→H (2^(t^L))≤2^(C*t^A)) :
    ∃ G : AdviceSeed, G.m=p ∧ Satisfies (hull G) V0.Axiom ∧
      (∀ e n s, Holds (hull G) n s (MOD (p^(e+1)))) ∧
      (∀ e n s, Holds (hull G) n s (nativeOnly (p^(e+1)))) ∧
      (∀ φ : Formula, UniversalTruth ATG.StandardV0.stdCanonical φ → UniversalTruth (hull G) φ) ∧
      (∀ n s, ¬Holds (hull G) n s UDecFormula) ∧
      (∀ n s, ¬Holds (hull G) n s TDecFormula) := by
  obtain ⟨G,hp,hV,hU⟩:=genuine_UDec_countermodel p q hpq C A B L hA hAB hBL H hH
  have hm : 0<G.m := hp ▸ (Fact.out : Nat.Prime p).pos
  refine ⟨G,hp,hV,?_,?_,true_universal_bounded G,hU,?_⟩
  · intro e n s
    rw [←hp]
    exact actual_primePower G hm e n s
  · intro e n s
    rw [←hp]
    exact actual_nativePrimePower G hm e n s
  · intro n s h
    exact hU n s (TDec_implies_UDec_holds (hull G) hV n s h)

#print axioms actual_primePower
#print axioms actual_nativePrimePower
#print axioms actual_anchor_terminal_countermodel
end
end ATG.GuardedModuloCompiler
