import GuardedSquareTerminal
import PaperISubpowerAvoidance

/-! Actual terminal countermodel from arbitrary subpower guarded native
cap with polynomial relation between host and hard input lengths. -/
namespace ATG.GuardedSquareSeed
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.GuardedAdviceAppointment ATG.GuardedAdviceSeedModel ATG.GuardedAdviceUniversal
open ATG.GuardedModuloCompiler ATGPaperIIINativeOnly ATGPaperIIIModTheory
open PaperI.ActualDecisionSyntax PaperI.SubpowerAvoidance
open PaperI.Native PaperI.NativeFormula
noncomputable section

theorem actual_square_finite (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (H : Nat→Nat) (hH : SubpowerCap H) : SquareFinite p q H := by
  intro k
  obtain ⟨t₀,h⟩:=actual_uniform_subpower_advice_avoidance p q hpq H hH (fun j : Fin k=>codeAt j.val)
  let t:=max t₀ k
  obtain ⟨X,hX,hfail⟩:=h t (le_max_left _ _)
  let x : SGen q:=⟨(t,X),by simpa using hX⟩
  refine ⟨x,le_max_right _ _,?_⟩
  intro a ha j hj
  change ¬ATGPaperIIIModSyntax.ModLocal q X.length (trim X)
    (ATG.CoordinateResourcePrograms.getS (runA p H (2^(2*t)) X a (codeAt j)))
  rw [hX]
  exact hfail ⟨j,hj⟩ a (fun m=>by
    have hh:=ha m
    change a m≤T X.length at hh
    simpa [hX] using hh)

/-- Actual countermodel at any chosen subpower cap, not just a fixed
stretched-log rational scale. It also retains all prime-power anchors
and all true bounded universal facts. The actual source generator and
bounded appointment values remain exposed for standard grants closure. -/
theorem arbitrary_subpower_terminal_countermodel (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (H : Nat→Nat) (hH : SubpowerCap H) :
    ∃ x : Nat→SGen q,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i j,(ts i).getD j 0≤time (x i)) ∧
      let G:=sqSeed p H x ts
      Satisfies (hull G) V0.Axiom ∧
      (∀ e n s, Holds (hull G) n s (MOD (p^(e+1)))) ∧
      (∀ e n s, Holds (hull G) n s (nativeOnly (p^(e+1)))) ∧
      (∀ φ : Formula, UniversalTruth ATG.StandardV0.stdCanonical φ → UniversalTruth (hull G) φ) ∧
      (∀ n s, ¬Holds (hull G) n s UDecFormula) ∧
      (∀ n s, ¬Holds (hull G) n s TDecFormula) := by
  obtain ⟨x,ts,hx,ha,hU,hT⟩:=square_countermodel p q (Fact.out : Nat.Prime q).pos H
    (actual_square_finite p q hpq H hH)
  let G:=sqSeed p H x ts
  have hp : 0<G.m := (Fact.out : Nat.Prime p).pos
  refine ⟨x,ts,hx,ha,actual_satisfies_V0 G,?_,?_,true_universal_bounded G,hU,hT⟩
  · intro e n s; exact actual_primePower G hp e n s
  · intro e n s; exact actual_nativePrimePower G hp e n s

#print axioms actual_square_finite
#print axioms arbitrary_subpower_terminal_countermodel
end
end ATG.GuardedSquareSeed
