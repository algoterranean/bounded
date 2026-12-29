import PaperIIBinarySATFinal1071

/-!
Exact I2 and U1 in the *actual* formed binary language and its true
universal-open axiom extension.  These are the original closed literal
BinaryTDec sentence and the original finite first-order proof calculus;
no general proof-soundness premise, no assumed positive model, no
separate standard hardness premise in the positive-model result.

The final alias lemmas handle ordinary numerical function symbols with
an explicitly supplied intrinsic representative.  They do not assert
a new all-semantic-FP version of Cobham's theorem.
-/
namespace ATG.PaperII.SevenTrueOpen2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinaryBridge1071 ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinarySharpSAT1071
open ATG.PaperII.ActualPCMModel1070 ATG.PaperII.OrdinaryTV0Independence1070
open ATG.PaperII.OrdinaryOldTotal1070 ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker ATG.PaperII.BinarySATFinal1071
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 2000000

abbrev Bits := PaperI.Native.Bits

/-- Every universally closed, standard-true open formula of the actual
binary formed function language, with no effectiveness restriction. -/
def TrueOpenExtra (p : Form 0) : Prop :=
  ∃ (n : Nat) (q : OpenFormula n),
    (∀ x : Args n, standardEval x q) ∧ p = closeAll (embedOpen q)

/-- Preserve the original printed/intrinsic sharp ordinary induction
envelope, in addition to all true universal-open formed formulas. -/
def TrueSharpExtra (p : Form 0) : Prop :=
  SharpExtra p ∨ TrueOpenExtra p

/-- Actual finite derivations in the archived natural deduction calculus. -/
def TrueSharpProvable (p : Form 0) : Prop :=
  ∃ Γ : List (Form 0), (∀ q ∈ Γ, TrueSharpExtra q) ∧ Derives Γ p

theorem sharp_provable_in_true_sharp {p : Form 0} (h : SharpProvable p) :
    TrueSharpProvable p := by
  obtain ⟨Γ, hΓ, d⟩ := h
  exact ⟨Γ, fun q hq => Or.inl (hΓ q hq), d⟩

theorem true_open_standard_axiom (p : Form 0) (hp : TrueOpenExtra p) :
    Holds standardStructure Fin.elim0 p := by
  obtain ⟨n,q,hq,rfl⟩ := hp
  exact closeAll_true standardStructure _ (fun x => (standard_open q x).mpr (hq x))

theorem true_sharp_standard_axiom (p : Form 0) (hp : TrueSharpExtra p) :
    Holds standardStructure Fin.elim0 p :=
  hp.elim (sharp_standard_axiom p) (true_open_standard_axiom p)

theorem true_open_source_axiom (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    (p : Form 0) (hp : TrueOpenExtra p) :
    Holds (model U g C) Fin.elim0 p := by
  obtain ⟨n,q,hq,rfl⟩ := hp
  exact closeAll_true (model U g C) _ (universal_open U g C q hq)

/-- The *same actual* PCM quotient as in BinarySATFinal1071 gives a
model of BinaryTDec, all its intrinsic PV axioms, all sharp extra
ordinary induction instances, and every true universal-open formed
formula.  This theorem uses PCM alone. -/
theorem pcm_true_sharp_positive_model (pcm : PCM V FP PS H PC) :
    ∃ M : Structure,
      (∀ {n : Nat} (p : Form n), Ax p → ∀ x : Env M n, Holds M x p) ∧
      (∀ p : Form 0, TrueSharpExtra p → Holds M Fin.elim0 p) ∧
      Holds M Fin.elim0 BinaryTDec := by
  obtain ⟨P,cl,hg,ht,_hV0⟩ := actual_pcm_model pcm
  let C : BClosed P.U P.g :=
    closure_from_compile P.U P.g cl (fun _ c => code_compile actual_mul actual_notation c)
  let M := model P.U P.g C
  have hax : ∀ {n : Nat} (p : Form n), Ax p → ∀ x : Env M n, Holds M x p :=
    noninduction_axioms P.U P.g C (actual_pind P.U P.g cl C)
  refine ⟨M,hax,?_,?_⟩
  · intro p hp
    rcases hp with hp | hp
    · obtain ⟨n,q,hq,rfl⟩ := hp
      exact closeAll_true M _ (actual_sharp P.U P.g cl C q hq)
    · exact true_open_source_axiom P.U P.g C p hp
  · apply binary_bridge_truth (bridge P.U P.g cl C)
    intro n s
    exact typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s

/-- Cycles 2417--2424 U1, stronger actual formed language. -/
theorem U1_pcm (pcm : PCM V FP PS H PC) :
    ¬ TrueSharpProvable (.not BinaryTDec) := by
  obtain ⟨M,hax,hExtra,hDec⟩ := pcm_true_sharp_positive_model pcm
  rintro ⟨Γ,hΓ,d⟩
  exact (sound M hax d Fin.elim0 (fun p hp => hExtra p (hΓ p hp))) hDec

theorem U1_ious (io : IOUS V FP H) :
    ¬ TrueSharpProvable (.not BinaryTDec) :=
  U1_pcm (PCMIOUSActual1068.actual_ious_implies_pcm io)

/-- Bare original sharp PV is an actual subcalculus. -/
theorem U1_bare_pcm (pcm : PCM V FP PS H PC) :
    ¬ SharpProvable (.not BinaryTDec) :=
  fun h => U1_pcm pcm (sharp_provable_in_true_sharp h)

theorem U1_bare_ious (io : IOUS V FP H) :
    ¬ SharpProvable (.not BinaryTDec) :=
  fun h => U1_ious io (sharp_provable_in_true_sharp h)

/-- The separate opposite polarity uses conventional standard P≠NP,
exactly via the old closed-sentence standard-interpretation theorem. -/
theorem true_sharp_standard_nonproof (hne : PneqNP) :
    ¬ TrueSharpProvable BinaryTDec := by
  rintro ⟨Γ,hΓ,d⟩
  apply hne
  apply binary_standard_iff.mp
  apply sound standardStructure standard_axioms d Fin.elim0
  intro p hp
  exact true_sharp_standard_axiom p (hΓ p hp)

/-- Cycles 2417--2424 I2, stronger actual formed language. -/
theorem I2_pcm (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ TrueSharpProvable BinaryTDec ∧ ¬ TrueSharpProvable (.not BinaryTDec) :=
  ⟨true_sharp_standard_nonproof hne,U1_pcm pcm⟩

theorem I2_ious (io : IOUS V FP H) (hne : PneqNP) :
    ¬ TrueSharpProvable BinaryTDec ∧ ¬ TrueSharpProvable (.not BinaryTDec) :=
  ⟨true_sharp_standard_nonproof hne,U1_ious io⟩

theorem I2_bare_pcm (pcm : PCM V FP PS H PC) (hne : PneqNP) :
    ¬ SharpProvable BinaryTDec ∧ ¬ SharpProvable (.not BinaryTDec) :=
  ⟨binary_sat_standard_nonproof hne,U1_bare_pcm pcm⟩

theorem I2_bare_ious (io : IOUS V FP H) (hne : PneqNP) :
    ¬ SharpProvable BinaryTDec ∧ ¬ SharpProvable (.not BinaryTDec) :=
  ⟨binary_sat_standard_nonproof hne,U1_bare_ious io⟩

/-- Two different intrinsic codes with exactly the same ordinary
numerical function agree in the actual source quotient.  Consequently
a semantic numerical function that has a formed representative can
be interpreted in this carrier without any choice dependence. -/
theorem model_code_extensional (U : Large Bits) (g : Nat → Routine) (C : BClosed U g)
    {n : Nat} (c d : Code n)
    (h : ∀ x : Args n, evalCode c x = evalCode d x)
    (a : Fin n → BCar U g) :
    (model U g C).func c a = (model U g C).func d a := by
  change bqrep _ _ = bqrep _ _
  apply (bqrep_eq _ _ _ _).mpr
  exact U.mono (fun i _ => h (fun j => bchoose (a j) i)) U.whole

/-- A named ordinary standard function together with its *actual*
intrinsic representative.  Neither totality nor representability is
inferred from a mere polynomial-output size estimate. -/
structure RealizedAlias (n : Nat) where
  numerical : Args n → Nat
  representative : Code n
  realized : ∀ x : Args n, evalCode representative x = numerical x

def interpretAlias (M : Structure) {n : Nat} (f : RealizedAlias n)
    (x : Env M n) : M.Carrier := M.func f.representative x

theorem alias_standard {n : Nat} (f : RealizedAlias n) (x : Args n) :
    interpretAlias standardStructure f x = f.numerical x :=
  f.realized x

theorem alias_independent_of_representative (U : Large Bits) (g : Nat → Routine)
    (C : BClosed U g) {n : Nat} (f h : RealizedAlias n)
    (eqStd : ∀ x : Args n, f.numerical x = h.numerical x)
    (x : Env (model U g C) n) :
    interpretAlias (model U g C) f x = interpretAlias (model U g C) h x := by
  unfold interpretAlias
  exact model_code_extensional U g C f.representative h.representative
    (fun a => (f.realized a).trans ((eqStd a).trans (h.realized a).symm)) x

#print axioms pcm_true_sharp_positive_model
#print axioms U1_pcm
#print axioms U1_ious
#print axioms U1_bare_pcm
#print axioms U1_bare_ious
#print axioms I2_pcm
#print axioms I2_ious
#print axioms I2_bare_pcm
#print axioms I2_bare_ious
#print axioms model_code_extensional
#print axioms alias_independent_of_representative

end
end ATG.PaperII.SevenTrueOpen2418
