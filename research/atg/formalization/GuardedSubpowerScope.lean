import GuardedSubpowerWholeTheory

/-! Formalization of Paper I Rev941 Theorem 1 (parity terminal): source
scope includes nonmonotone standard subpower input-budget bounds. -/
namespace ATG.GuardedSubpowerDiagonal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardStrings ATG.StandardV0
open PaperI.AdviceTheory PaperI.ActualDecisionSyntax PaperI.Native
noncomputable section

def monotoneEnvelope (f : Nat→Nat) (u : Nat) : Nat := prefixes (fun j _=>f j) 0 u

theorem monotoneEnvelope_bounds (f : Nat→Nat) (j u : Nat) (h : j≤u) :
    f j≤monotoneEnvelope f u :=
  prefix_contains (fun j _=>f j) 0 u j h

theorem prefixes_pow_of_components (F : Nat→Nat→Nat) (t k d v : Nat)
    (h1 : 1≤v) (h : ∀ j≤k,(F j t)^d≤v) :
    (prefixes F t k)^d≤v := by
  induction k with
  | zero=>exact max_pow_le (by simpa) (h 0 (by omega))
  | succ k ih=>exact max_pow_le (ih (fun j hj=>h j (by omega))) (h (k+1) le_rfl)

theorem monotoneEnvelope_subpower (f : Nat→Nat) (hf : StandardSubpower f) :
    StandardSubpower (monotoneEnvelope f) := by
  intro d
  obtain ⟨a,ha⟩:=hf d
  let M:=monotoneEnvelope f a
  refine ⟨max (max a (M^d)) 1,fun u hu=>?_⟩
  have h1 : 1≤u := (le_max_right _ _).trans hu
  have hm : M^d≤u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  apply prefixes_pow_of_components _ _ _ _ _ h1
  intro j hj
  by_cases hj' : a≤j
  · exact (ha j hj').trans hj
  · exact (Nat.pow_le_pow_left (monotoneEnvelope_bounds f j a (by omega)) d).trans hm

theorem guard_of_request_bound (g : Formula) (k b : Nat) (hk : 0<k) (hb : b<k)
    (hscope : formulaScoped k k g) (f : Nat→Nat) (hf : StandardSubpower f)
    (hreq : ∀ (n : NEnv stdModel) (s : SEnv stdModel),
      Eval stdModel n s g→(show Nat from n 0)≤f (n b)) :
    subpowerGuards g := by
  refine ⟨monotoneEnvelope f,⟨k,hk,hscope,?_⟩,monotoneEnvelope_subpower f hf⟩
  intro u n s hn hs hg
  exact ⟨hn 0 hk,(hreq n s hg).trans (monotoneEnvelope_bounds f (n b) u (hn b hb))⟩

theorem every_prime_terminal_nonproof (p : Nat) [Fact p.Prime] :
    ¬Provable (theory p subpowerGuards) UDecFormula ∧
    ¬Provable (theory p subpowerGuards) TDecFormula := by
  by_cases hp:p=2
  · haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact actual_full_subpower_nonproof p 3 (by omega)
  · haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact actual_full_subpower_nonproof p 2 hp

theorem parity_terminal_nonproof :
    ¬Provable (theory 2 subpowerGuards) UDecFormula ∧
    ¬Provable (theory 2 subpowerGuards) TDecFormula := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact every_prime_terminal_nonproof 2

theorem every_prime_terminal_independence_if_standard (p : Nat) [Fact p.Prime]
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    (Holds stdCanonical n s UDecFormula→
      ¬Provable (theory p subpowerGuards) UDecFormula ∧
      ¬Provable (theory p subpowerGuards) (.not UDecFormula)) ∧
    (Holds stdCanonical n s TDecFormula→
      ¬Provable (theory p subpowerGuards) TDecFormula ∧
      ¬Provable (theory p subpowerGuards) (.not TDecFormula)) := by
  have hS:=std_satisfies_theory p (Fact.out : Nat.Prime p).pos subpowerGuards
  have hN:=every_prime_terminal_nonproof p
  exact ⟨fun h=>⟨hN.1,fun d=>theorem_sound d _ hS n s h⟩,
    fun h=>⟨hN.2,fun d=>theorem_sound d _ hS n s h⟩⟩

#print axioms monotoneEnvelope_bounds
#print axioms prefixes_pow_of_components
#print axioms monotoneEnvelope_subpower
#print axioms guard_of_request_bound
#print axioms every_prime_terminal_nonproof
#print axioms parity_terminal_nonproof
#print axioms every_prime_terminal_independence_if_standard
end
end ATG.GuardedSubpowerDiagonal
