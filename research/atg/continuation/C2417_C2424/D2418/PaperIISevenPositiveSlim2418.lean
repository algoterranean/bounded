import PaperIIOrdinaryOldTotal1070
import PaperIISourceOrdinaryTerminal1070
import PaperIIBinaryBridge1071
import PaperIIBinaryCNCompiler1071
import PaperIIBinaryCNMul1071
import PaperIIBinaryCNNotationFinal1071
import PaperIIBinarySourceSharpSlim2418
import PaperIIPCMIOUSActual1068

/-! U1 with the historical exact D_bin formula and standalone actual PCM
positive model. Refactors the coordinate proof and intrinsic sharp axiom
grammar to avoid importing unrelated standard machine equivalence proofs. -/
namespace ATG.PaperII.SevenPositiveSlim2418
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinaryBridge1071 ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.ActualPCMModel1070
open ATG.PaperII.OrdinaryOldTotal1070 ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker ATG.PaperII.BinarySourceInduction1071
open ATG.PaperII.SourceV0Comprehension1070 ATG.PaperII.SourceOrdinaryTerminal1070
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.PCMIndexedHull
open ATG.BinaryPVSharpSearch1071 ATG.BinaryPVLiteralGrammar
open PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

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

theorem actual_mul : MulCompiler := ⟨BinaryCNMul1071.mulCode, BinaryCNMul1071.mul_rep⟩

theorem actual_notation : NotationCompiler := by
  intro n g h0 h1 b G H0 H1 B gr h0r h1r br
  exact ⟨BinaryCNNotationCore1071.notationCode G H0 H1 B,
    BinaryCNNotationFinal1071.notation_rep g h0 h1 b G H0 H1 B gr h0r h1r br⟩

theorem actual_terminal_transfer (U : Large Bits) (g : Nat → Routine) (cl : CNClosed U g)
    (hg : Covers g) : TerminalTransfer U g cl := by
  intro E F d t Z W v hd hv
  exact (old_terminal_coord U g cl hg (old_satisfies_V0 U g cl) E F d hd v).mpr ⟨t,Z,W,hv⟩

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
    noninduction_axioms P.U P.g C (fun p x => source_pind P.U P.g C p x)
  refine ⟨M,hax,?_,?_⟩
  · intro p hp
    rcases hp with hp | hp
    · obtain ⟨n,q,rfl⟩ := hp
      exact closeAll_true M _ (BinarySourceSharpSlim2418.sharp_ordinary P.U P.g C q)
    · obtain ⟨n,q,hq,rfl⟩ := hp
      exact closeAll_true M _ (universal_open P.U P.g C q hq)
  · unfold BinaryTDec closed
    exact (compile_exact (bridge P.U P.g cl C) _ _ _ _).mpr
      (typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht _ _)

theorem U1_pcm (pcm : PCM V FP PS H PC) :
    ¬ TrueSharpProvable (.not BinaryTDec) := by
  obtain ⟨M,hax,hExtra,hDec⟩ := pcm_true_sharp_positive_model pcm
  rintro ⟨Γ,hΓ,d⟩
  exact (sound M hax d Fin.elim0 (fun p hp => hExtra p (hΓ p hp))) hDec

theorem U1_ious (io : IOUS V FP H) : ¬ TrueSharpProvable (.not BinaryTDec) :=
  U1_pcm (PCMIOUSActual1068.actual_ious_implies_pcm io)

#print axioms pcm_true_sharp_positive_model
#print axioms U1_pcm
#print axioms U1_ious
end
end ATG.PaperII.SevenPositiveSlim2418
