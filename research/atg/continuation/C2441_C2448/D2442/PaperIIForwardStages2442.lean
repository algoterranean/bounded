import PaperIITupleNativeStages2442
import PaperIIFormedCheckSyntax2434
import PaperIIConventionalNPBridge

/-! Actual standard native-to-ordinary verifier assembler, separated
from the intrinsic code implementation. The only local interfaces are
native realizers of already formed numerical codes and canonical trim.
The archived intrinsic CN compiler supplies the former; the archived
physical native trim program supplies the latter. -/
namespace ATG.PaperII.ForwardStages2442
open ATG.C2430 ATG.PaperII.TupleCert2434 ATG.PaperII.TupleNativeStages2442
open ATG.PaperII.StrictSDNative2434 ATG.PaperII.FormedCheckSyntax2434
open ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMRecordHeadStep
open ATG.PaperII.PCMBooleanComp ATG.PaperII.PCMWordCompFull
open ATG.PaperII.PCMConjunctionFull ATG.PaperII.ConePack
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVOpenInduction ATG.BinaryPVSharpSearch1071
open PaperI.Native PaperI.RawSearchDecisionCompiler
open PNP.Complexity PNP.Strings PNP.Problems PNP.TM
open ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 1000000

def inputCode {n : Nat} (x : Args n) : Word :=
  encode (List.ofFn (fun j=>(x j).bits))

def NativeCodeRealizer : Prop :=
  ∀ {n : Nat} (c : Code n), ∃ f : Word→Word, WRep f ∧
    ∀ x : Args n, f (inputCode x)=(evalCode c x).bits

theorem native_test_rep (hc : NativeCodeRealizer) {n : Nat} (p : OpenFormula n) :
    ∃ f : Word→Bool, BRep f ∧
      ∀ x : Args n, f (inputCode x)=true ↔ standardEval x p := by
  obtain ⟨f,hf,he⟩:=hc (.compose (testOpen p))
  refine ⟨eqW f (fun _=>[true]),eqW_rep _ _ hf (ProducerBasic.const_rep [true]),?_⟩
  intro x
  rw [eqW_exact,he]
  exact testOpen_bits_iff p x

theorem bool_rep_inP {f : Word→Bool} (hf : BRep f) :
    inP (fun w=>f w=true) := by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine r
  apply PaperI.ConventionalInit.total_native_runner_inP _ E C d hd hp
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  exact ⟨t,cs,f F,ht,hfirst,by rwa [hr F] at hfinal,Iff.rfl⟩

theorem actual_check_inP (hc : NativeCodeRealizer) (ht : WRep trim)
    {n : Nat} {P : Args n→Prop} (C : Cert P) :
    inP (checkLang C) := by
  obtain ⟨f,hf,he⟩:=native_test_rep hc (certOpen C)
  let check := fun w=>(parseSD w).isSome && f (nativeInput n w)
  have hcheck : BRep check :=
    conjunction _ _ strict_valid_rep (boolComp _ _ hf (nativeInput_rep ht n))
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
      change checkLang C (encodeSD a b) ↔ f (inputCode (push (decodeBits b) (tupleDecode n a)))=true
      rw [he,certOpen_exact,checkLang_exact]
  rw [hEq]
  exact bool_rep_inP hcheck

theorem formed_to_ordinary_sound (hc : NativeCodeRealizer) (ht : WRep trim)
    {n : Nat} (P : Args n→Prop) :
    FormedNP P → TupleNP P := by
  intro ⟨C⟩
  exact formed_np_from_actual_checker C (actual_check_inP hc ht C)

#print axioms native_test_rep
#print axioms bool_rep_inP
#print axioms actual_check_inP
#print axioms formed_to_ordinary_sound
end
end ATG.PaperII.ForwardStages2442
