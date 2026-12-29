import PaperIITupleNativeInput2434
import PaperIIFormedCheckSyntax2434
import PaperIIBinaryCNCompiler1071
import PaperIIBinaryCNMul1071
import PaperIIBinaryCNNotationFinal1071
import PaperIISourceCNComplete
import BinaryPVSharpSearch1071
import PaperIIConventionalNPBridge

/-! End-to-end formed→ordinary NP verifier compiler.
The native numerical compilation is obtained from the actual archived
bit-string code compiler and uniform CN native kernels; the ordinary
machine is obtained from the actual native-to-single-tape simulator.
No new computation hypothesis is inserted. -/
namespace ATG.PaperII.FormedToOrdinary2434
open ATG.C2430 ATG.PaperII.TupleCert2434 ATG.PaperII.TupleNativeInput2434
open ATG.PaperII.StrictSDNative2434 ATG.PaperII.FormedCheckSyntax2434
open ATG.PaperII.BinaryCNCompiler1071 ATG.PaperII.BinaryCNBase1071
open ATG.PaperII.SourceCNComplete ATG.PaperII.SourceUniformFormation
open ATG.PaperII.SourceNativeEnv
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordHeadStep
open ATG.PaperII.PCMBooleanComp ATG.PaperII.PCMWordCompFull
open ATG.PaperII.PCMConjunctionFull
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVOpenInduction ATG.BinaryPVSharpSearch1071
open ATG.BinaryPVCNCompiler
open PaperI.Native PaperI.RawSearchDecisionCompiler
open PNP.Complexity PNP.Strings PNP.Problems PNP.TM
open ATG.GrammarVPVFormation (realizeCode)
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_mul : MulCompiler :=
  ⟨BinaryCNMul1071.mulCode,BinaryCNMul1071.mul_rep⟩

theorem actual_notation : NotationCompiler := by
  intro n g h0 h1 b G H0 H1 B gr h0r h1r br
  exact ⟨BinaryCNNotationCore1071.notationCode G H0 H1 B,
    BinaryCNNotationFinal1071.notation_rep g h0 h1 b G H0 H1 B gr h0r h1r br⟩

theorem native_code_rep {n : Nat} (c : Code n) :
    ∃ f : Word→Word, WRep f ∧
      ∀ x : Args n, f (encodeEnv (args x))=(evalCode c x).bits := by
  obtain ⟨d,hd⟩:=code_compile actual_mul actual_notation c
  obtain ⟨f,hf,he⟩:=code_uniform nativeKernels d
  refine ⟨f,hf,fun x=>?_⟩
  rw [he]
  exact hd x

theorem native_test_rep {n : Nat} (p : OpenFormula n) :
    ∃ f : Word→Bool, BRep f ∧
      ∀ x : Args n, f (encodeEnv (args x))=true ↔ standardEval x p := by
  obtain ⟨f,hf,he⟩:=native_code_rep (.compose (testOpen p))
  refine ⟨eqW f (fun _=>[true]),eqW_rep _ _ hf (ProducerBasic.const_rep [true]),?_⟩
  intro x
  rw [eqW_exact,he]
  change (evalTerm (testOpen p) x).bits=[true]↔standardEval x p
  exact testOpen_bits_iff p x

theorem bool_rep_inP {f : Word→Bool} (hf : BRep f) :
    inP (fun w=>f w=true) := by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine r
  apply PaperI.ConventionalInit.total_native_runner_inP _ E C d hd hp
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  exact ⟨t,cs,f F,ht,hfirst,by rwa [hr F] at hfinal,Iff.rfl⟩

theorem actual_check_inP {n : Nat} {P : Args n→Prop} (C : Cert P) :
    inP (checkLang C) := by
  obtain ⟨f,hf,he⟩:=native_test_rep (certOpen C)
  let check := fun w=>(parseSD w).isSome && f (nativeInput n w)
  have hcheck : BRep check :=
    conjunction _ _ strict_valid_rep (boolComp _ _ hf (nativeInput_rep n))
  have hEq : checkLang C = (fun w=>check w=true) := by
    funext w
    apply propext
    cases hp:parseSD w with
    | none => simp [checkLang,check,hp]
    | some ab =>
      obtain ⟨a,b⟩:=ab
      have hW:=parse_sound w a b hp
      rw [hW]
      unfold check
      rw [decode_encodeSD,nativeInput_exact]
      simp only [Option.isSome_some,Bool.true_and]
      rw [he,certOpen_exact,checkLang_exact]
  rw [hEq]
  exact bool_rep_inP hcheck

theorem formed_to_ordinary_sound {n : Nat} (P : Args n→Prop) :
    FormedNP P → TupleNP P := by
  intro ⟨C⟩
  exact formed_np_from_actual_checker C (actual_check_inP C)

#print axioms native_code_rep
#print axioms native_test_rep
#print axioms certOpen_exact
#print axioms bool_rep_inP
#print axioms actual_check_inP
#print axioms formed_to_ordinary_sound
end
end ATG.PaperII.FormedToOrdinary2434
