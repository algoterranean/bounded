import PaperIAdviceGrant
import PaperISubpowerAvoidance
import GuardedModuloCompilerTheory

/-! Whole old-language theory wrapper for the actual named advice hull.
Explicit standard time envelopes and polynomial hull growth produce the
literal separately fixed native grants, rather than postulating trace closure. -/
set_option maxHeartbeats 1000000
namespace PaperI.AdviceTheory
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms ATG.GuardedAdviceUniversal
open ATG.GuardedResourcePrograms ATG.GuardedAdviceEncoding ATG.CoordinateResourcePrograms
open PaperI.Native PaperI.AdviceGrant PaperI.ActualDecisionSyntax
open ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIINativeOnly
open ATG.GuardedModuloCompiler
noncomputable section

def HullGrowth (G : AdviceSeed) : Prop :=
  ∀ a : AProgram, ∃ d,∀ᶠ i in (U : Filter Nat),
    nr G a i≤(G.host i+2)^d ∧ (sr G a i).length≤(G.host i+2)^d

theorem hull_growth (G : AdviceSeed)
    (hpack : ∀ k,∀ᶠ i in (U : Filter Nat),packSize (G.input i).length k≤G.host i+2)
    (hadv : ∀ᶠ i in (U : Filter Nat),∀ j,G.advice i j≤T (G.input i).length) :
    HullGrowth G := by
  intro a
  obtain ⟨d,hd⟩ := budget_growth G.m (lower a)
  refine ⟨d,?_⟩
  apply ((hpack (support a)).and hadv).mono
  intro i hi
  have hX : (pack (G.input i).length (support a) (G.advice i) (G.input i)).length≤G.host i+2 := by
    rw [pack_length];exact hi.1
  have hrun := run_bound G.m G.cap (G.host i) _ hX (lower a)
  rw [lower_correct _ _ _ _ _ _ _ rfl (fun j _=>hi.2 j) a le_rfl] at hrun
  exact ⟨(bound_getN hrun).trans (hd _),(bound_getS hrun).2.trans (hd _)⟩

def TimeEnvelope (g : Formula) (f : Nat→Nat) : Prop :=
  ∃ k : Nat,0<k ∧ formulaScoped k k g ∧
    ∀ u (n : NEnv stdModel) (s : SEnv stdModel),
      (∀ j<k,(show Nat from n j)≤u)→(∀ j<k,(s j).length≤u)→Eval stdModel n s g→(show Nat from n 0)≤u ∧ (show Nat from n 0)≤f u

theorem finite_env_bound (G : AdviceSeed) (hg : HullGrowth G) (n : NEnv (hull G)) (s : SEnv (hull G)) (k : Nat) :
    ∃ d,∀ᶠ i in (U : Filter Nat),
      (∀ j<k, RepNums G n j i≤(G.host i+2)^d) ∧ (∀ j<k,(RepStrs G s j i).length≤(G.host i+2)^d) := by
  induction k with
  | zero=>exact ⟨0,Filter.Eventually.of_forall fun _=>⟨fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩⟩
  | succ k ih=>
    obtain ⟨d,hd⟩:=ih
    obtain ⟨dn,hn⟩:=hg (nName G (n k))
    obtain ⟨ds,hs⟩:=hg (sName G (s k))
    let e:=max (max d dn) ds
    refine ⟨e,?_⟩
    apply ((hd.and hn).and hs).mono
    intro i hi
    have hbase : 0<G.host i+2 := by omega
    have h0 := Nat.pow_le_pow_right hbase (show d≤e from (le_max_left _ _).trans (le_max_left _ _))
    have h1 := Nat.pow_le_pow_right hbase (show dn≤e from (le_max_right _ _).trans (le_max_left _ _))
    have h2 := Nat.pow_le_pow_right hbase (show ds≤e from le_max_right _ _)
    constructor
    · intro j hj
      by_cases he:j=k
      · subst j;exact hi.1.2.1.trans h1
      · exact (hi.1.1.1 j (by omega)).trans h0
    · intro j hj
      by_cases he:j=k
      · subst j;exact hi.2.2.trans h2
      · exact (hi.1.1.2 j (by omega)).trans h0

theorem adequate_of_envelope (G : AdviceSeed) (hg : HullGrowth G) (g : Formula) (f : Nat→Nat)
    (hf : TimeEnvelope g f)
    (hcap : ∀ d,∀ᶠ i in (U : Filter Nat), f ((G.host i+2)^d)≤G.cap (G.host i)) :
    CapAdequate G g := by
  intro n s
  obtain ⟨k,hk,hscope,he⟩:=hf
  obtain ⟨d,hd⟩:=finite_env_bound G hg n s k
  apply (hd.and (hcap d)).mono
  intro i hi h
  exact (he _ _ _ hi.1.1 hi.1.2 h).2.trans hi.2

/-- Actual literal theory includes all standard-true pure universal matrices,
all fixed powers of one prime in residue and full-scanner form, and each
separately fixed legal native grant from a designated guard class. -/
def theory (p : Nat) (guards : Formula→Prop) (φ : FullFormula) : Prop :=
  V0.Axiom φ ∨ (∃ f : Formula,φ=.bounded f ∧ UniversalTruth stdCanonical f) ∨
  (∃ e : Nat,φ=MOD (p^(e+1))) ∨ (∃ e : Nat,φ=nativeOnly (p^(e+1))) ∨
  ∃ (g : Formula) (E : Bits) (C : Code),guards g ∧ parseMarked .search E=some C ∧ φ=nativeGrant g E C

theorem hull_satisfies_theory (G : AdviceSeed) (hm : 0<G.m) (guards : Formula→Prop)
    (hcap : ∀ g,guards g→CapAdequate G g) : Satisfies (hull G) (theory G.m guards) := by
  intro φ h n s
  rcases h with hV|⟨f,rfl,ht⟩|⟨e,rfl⟩|⟨e,rfl⟩|⟨g,E,C,hg,hp,rfl⟩
  · exact actual_satisfies_V0 G φ hV n s
  · exact true_universal_bounded G f ht n s
  · exact actual_primePower G hm e n s
  · exact actual_nativePrimePower G hm e n s
  · exact actual_native_grant G g (hcap _ hg) hp n s

theorem hull_terminal_nonproof (G : AdviceSeed) (hm : 0<G.m) (guards : Formula→Prop)
    (hcap : ∀ g,guards g→CapAdequate G g)
    (hU : ∀ n s,¬Holds (hull G) n s UDecFormula) :
    ¬Provable (theory G.m guards) UDecFormula ∧ ¬Provable (theory G.m guards) TDecFormula := by
  have hT := hull_satisfies_theory G hm guards hcap
  let n : NEnv (hull G) := fun _=>(hull G).zero
  let s : SEnv (hull G) := fun _=>defaultStr G
  exact ⟨countermodel_nonproof _ hT n s (hU n s),countermodel_nonproof _ hT n s
    (fun h=>hU n s (TDec_implies_UDec_holds _ (actual_satisfies_V0 G) n s h))⟩

theorem std_native_grant (g : Formula) {E : Bits} {C : Code}
    (hp : parseMarked .search E=some C) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (nativeGrant g E C) := by
  intro h
  have ha := (std_absoluteness _ n s).mp h
  obtain ⟨hE,raw,hF,hN⟩ := coordinate_native_ante g hp n s ha
  let w := ATG.GuardedGateCompiler.guardedWord E (n 0) (n 0) (mark raw)
  let W : stdCanonical.Str := ⟨w,ATG.GuardedGateCompiler.guardedWord_canon _ _ _ _⟩
  refine ⟨W,?_⟩
  have hW : checkPackedTrace .search E (mark raw) (n 0) W.val=true :=
    ATG.GuardedGateCompiler.guardedWord_correct le_rfl hp (unmark_mark raw)
  exact (std_absoluteness _ _ _).mpr (coordinate_native_check E C hp n s W hE hF hN hW)

theorem std_satisfies_theory (p : Nat) (hp : 0<p) (guards : Formula→Prop) :
    Satisfies stdCanonical (theory p guards) := by
  intro φ h n s
  rcases h with hV|⟨f,rfl,ht⟩|⟨e,rfl⟩|⟨e,rfl⟩|⟨g,E,C,hg,hp',rfl⟩
  · exact std_satisfies_V0 φ hV n s
  · exact ht n s
  · exact std_MOD_holds _ (Nat.pow_pos hp) n s
  · exact (nativeOnly_iff _ std_satisfies_V0 _ (Nat.pow_pos hp) n s).mpr
      (std_MOD_holds _ (Nat.pow_pos hp) n s)
  · exact std_native_grant g hp' n s

theorem terminal_independence_if_standard (G : AdviceSeed) (hm : 0<G.m) (guards : Formula→Prop)
    (hcap : ∀ g,guards g→CapAdequate G g)
    (hU : ∀ n s,¬Holds (hull G) n s UDecFormula)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    (Holds stdCanonical n s UDecFormula →
      ¬Provable (theory G.m guards) UDecFormula ∧ ¬Provable (theory G.m guards) (.not UDecFormula)) ∧
    (Holds stdCanonical n s TDecFormula →
      ¬Provable (theory G.m guards) TDecFormula ∧ ¬Provable (theory G.m guards) (.not TDecFormula)) := by
  have hT := hull_satisfies_theory G hm guards hcap
  have hS := std_satisfies_theory G.m hm guards
  have hs := hull_terminal_nonproof G hm guards hcap hU
  exact ⟨fun h=>⟨hs.1,fun d=>theorem_sound d _ hS n s h⟩,
    fun h=>⟨hs.2,fun d=>theorem_sound d _ hS n s h⟩⟩

#print axioms hull_growth
#print axioms finite_env_bound
#print axioms adequate_of_envelope
#print axioms hull_satisfies_theory
#print axioms hull_terminal_nonproof
#print axioms std_native_grant
#print axioms std_satisfies_theory
#print axioms terminal_independence_if_standard
end
end PaperI.AdviceTheory
