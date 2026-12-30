import PaperIIBinaryBridge1071
import PaperIIBinaryCNCompiler1071
import PaperIIBinaryCNMul1071
import PaperIIBinaryCNNotationFinal1071
import PaperIIBinarySourceSharpSlim2418
import PaperIOrdinaryVerifier

/-! Exact native source-carrier model transfer separated from the
costly PCM construction. This is not an assumed binary positive model:
the model is the actual source quotient, all intrinsic PV and inherited
sharp induction instances are proved, and its exact terminal sentence
is transported from the literal old-language terminal sentence. -/
namespace ATG.PaperII.ExactSourceTransfer2434
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinaryBridge1071 ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinarySourceInduction1071
open ATG.PaperII.SourceOldBinding1069
open ATG.BinaryPVLiteralGrammar ATG.BinaryPVSharpSearch1071
open PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 1000000

abbrev Bits := PaperI.Native.Bits

def BinaryTDec : Form 0 := closed OrdinaryTDecFormula

def TrueOpenExtra (p : Form 0) : Prop :=
  ∃ (n : Nat) (q : OpenFormula n),
    (∀ x : Args n, standardEval x q) ∧ p = closeAll (embedOpen q)

def SharpExtra (p : Form 0) : Prop :=
  ∃ (n : Nat) (q : Sharp (n+1)),
    p = closeAll (ordinaryIND (sharpB q))

def TrueSharpExtra (p : Form 0) : Prop := SharpExtra p ∨ TrueOpenExtra p

def TrueSharpProvable (p : Form 0) : Prop :=
  ∃ Γ : List (Form 0), (∀ q ∈ Γ, TrueSharpExtra q) ∧ Derives Γ p

theorem actual_mul : MulCompiler :=
  ⟨BinaryCNMul1071.mulCode,BinaryCNMul1071.mul_rep⟩

theorem actual_notation : NotationCompiler := by
  intro n g h0 h1 b G H0 H1 B gr h0r h1r br
  exact ⟨BinaryCNNotationCore1071.notationCode G H0 H1 B,
    BinaryCNNotationFinal1071.notation_rep g h0 h1 b G H0 H1 B gr h0r h1r br⟩

def sourceClosed (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    BClosed U g :=
  closure_from_compile U g cl (fun _ c=>code_compile actual_mul actual_notation c)

def sourceBinary (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    Structure := model U g (sourceClosed U g cl)

theorem exact_source_ax (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    ∀ {n : Nat} (p : Form n), Ax p → ∀ x : Env (sourceBinary U g cl) n,
      Holds (sourceBinary U g cl) x p :=
  noninduction_axioms U g (sourceClosed U g cl)
    (fun p x=>source_pind U g (sourceClosed U g cl) p x)

theorem exact_source_true_sharp (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    ∀ p : Form 0, TrueSharpExtra p → Holds (sourceBinary U g cl) Fin.elim0 p := by
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨n,q,rfl⟩:=hp
    exact closeAll_true _ _ (BinarySourceSharpSlim2418.sharp_ordinary U g (sourceClosed U g cl) q)
  · obtain ⟨n,q,hq,rfl⟩:=hp
    exact closeAll_true _ _ (universal_open U g (sourceClosed U g cl) q hq)

theorem exact_source_terminal (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    (h : ∀ (n : ATG.TwoSorted.NEnv (oldModel U g cl))
           (s : ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula) :
    Holds (sourceBinary U g cl) Fin.elim0 BinaryTDec := by
  unfold BinaryTDec closed sourceBinary
  exact (compile_exact (bridge U g cl (sourceClosed U g cl)) _ _ _ _).mpr (h _ _)

theorem exact_source_nonproof_neg (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    (h : ∀ (n : ATG.TwoSorted.NEnv (oldModel U g cl))
           (s : ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula) :
    ¬TrueSharpProvable (.not BinaryTDec) := by
  rintro ⟨Γ,hΓ,d⟩
  exact (sound (sourceBinary U g cl) (exact_source_ax U g cl) d Fin.elim0
    (fun p hp=>exact_source_true_sharp U g cl p (hΓ p hp)))
    (exact_source_terminal U g cl h)

theorem exact_standard_extra :
    ∀ p : Form 0, TrueSharpExtra p → Holds standardStructure Fin.elim0 p := by
  intro p hp
  rcases hp with hp | hp
  · obtain ⟨n,q,rfl⟩:=hp
    exact closeAll_true _ _ (ordinary_standard (sharpB q))
  · obtain ⟨n,q,hq,rfl⟩:=hp
    exact closeAll_true _ _ (fun x=>(standard_open q x).mpr (hq x))

theorem exact_standard_nonproof
    (h : ¬Holds standardStructure Fin.elim0 BinaryTDec) :
    ¬TrueSharpProvable BinaryTDec := by
  rintro ⟨Γ,hΓ,d⟩
  exact h (sound standardStructure standard_axioms d Fin.elim0
    (fun p hp=>exact_standard_extra p (hΓ p hp)))

theorem exact_independence_from_old_terminal_and_standard_negative
    (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    (h : ∀ (n : ATG.TwoSorted.NEnv (oldModel U g cl))
           (s : ATG.TwoSorted.SEnv (oldModel U g cl)),
      ATG.TwoSorted.FullFormula.Holds (oldModel U g cl) n s OrdinaryTDecFormula)
    (hne : ¬Holds standardStructure Fin.elim0 BinaryTDec) :
    ¬TrueSharpProvable BinaryTDec ∧ ¬TrueSharpProvable (.not BinaryTDec) :=
  ⟨exact_standard_nonproof hne,exact_source_nonproof_neg U g cl h⟩

#print axioms exact_standard_extra
#print axioms exact_standard_nonproof
#print axioms exact_independence_from_old_terminal_and_standard_negative
#print axioms exact_source_ax
#print axioms exact_source_true_sharp
#print axioms exact_source_terminal
#print axioms exact_source_nonproof_neg
end
end ATG.PaperII.ExactSourceTransfer2434
