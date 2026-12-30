import StrictWidth
import PaperIIBinarySATFinal1071
import PaperIISourceCNComplete
import PaperIISourceNativeTrim
import PaperIIConventionalSDWords
import PaperIIConventionalNPBridge
import BinaryPVComprehensionExact

/-! A fixed formed standard Boolean numeric checker is not merely
coordinate closed: translate its actual formation to CN code, compile
the uniform native operation, and use its actual canonical word output
on the self-delimiting input/witness format of the PNP clocked verifier. -/
namespace ATG.PaperII.PhysicalFormedVerifier2437
open PaperI.Native PCMKernelClosure
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVComprehensionExact
open ATG.CanonicalStrings
open ATG.PaperII.BinaryCNCompiler1071 ATG.PaperII.BinaryCNBase1071
open ATG.PaperII.BinarySATFinal1071
open SourceNativeEnv SourceUniformFormation SourceCNComplete
open SourceNativeTrim ConventionalSDWords
open ATG.GrammarVPVSorted
open PNP.Complexity PNP.Strings
noncomputable section

def paramWord {n : Nat} (x : Args n) : Word := encodeEnv (args x)

/-- The native word routine prepends a canonically decoded witness to
    the canonical tuple of free inputs, without changing tuple framing.
    Raw padded certificate suffixes are physically trimmed. -/
def envFromSD (w : Word) : Word :=
  mark (pairRaw (trimNative (bits true 0 w)) (bits false 0 w))

theorem envFromSD_rep : WRep envFromSD := by
  exact PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
    (PCMPairFull.pair _ _
      (PCMWordCompFull.wordComp _ _ trimNative_rep (bits_rep true)) (bits_rep false))

theorem envFromSD_exact {n : Nat} (x : Args n) (w : Word) :
    envFromSD (encodeSD (paramWord x) w) = paramWord (push (decodeBits w) x) := by
  unfold envFromSD
  rw [encode_bits,encode_bits,trimNative_exact]
  have hcanon : trim w = (decodeBits w).bits := by
    rw [←decode_trim]
    exact (decode_canon_bits _ (trim_canon _)).symm
  rw [hcanon,mark_pairRaw]
  simp only [paramWord,encodeEnv,List.ofFn_succ,ConePack.encode,args,encodeCar,push]
  rfl

/-- End-to-end physical native fixed Boolean checker for ANY formed
    code whose intended output is 1 on the accepted standard inputs.
    The actual CN translation and physically verified uniform compiler
    are used, not BClosed or an assumed native representation. -/
theorem formed_checker_BRep {n : Nat} (c : Code (n+1)) :
    ∃ f : Word → Bool, BRep f ∧
      ∀ (x : Args n) (w : Word),
        f (encodeSD (paramWord x) w) = true ↔ evalCode c (push (decodeBits w) x) = 1 := by
  obtain ⟨D,hD⟩ := code_compile actual_mul actual_notation c
  obtain ⟨F,hF,hstep⟩ := code_uniform SourceCNComplete.nativeKernels D
  let f := fun w => PCMRecordLocal.eqConst [true] (F (envFromSD w))
  have hb : BRep f := PCMBooleanComp.boolComp _ _ (PCMRecordLocal.eqConst_rep _)
    (PCMWordCompFull.wordComp _ _ hF envFromSD_rep)
  refine ⟨f,hb,?_⟩
  intro x w
  change PCMRecordLocal.eqConst [true] (F (envFromSD (encodeSD (paramWord x) w))) = true ↔ _
  rw [envFromSD_exact]
  have he : F (paramWord (push (decodeBits w) x)) =
      (evalCode c (push (decodeBits w) x)).bits := by
    rw [paramWord,hstep,hD]
    rfl
  rw [he]
  simp only [PCMRecordLocal.eqConst,beq_iff_eq]
  constructor
  · intro h
    have hh := congrArg decodeBits h
    rw [decode_bits] at hh
    exact hh
  · intro h
    rw [h]
    rfl

/-- Generic native-to-conventional decision bridge, as in the earlier
    exact SAT verifier theorem, but for any actual BRep predicate. -/
theorem native_BRep_inP (f : Word → Bool) (hf : BRep f) :
    inP (fun w => f w = true) := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨E,C,d,hd,hp,hT⟩ := total_decision_of_routine r
  apply PaperI.ConventionalInit.total_native_runner_inP _ E C d hd hp
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩ := hT F
  exact ⟨t,cs,f F,ht,hfirst,by rwa [hr F] at hfinal,Iff.rfl⟩

theorem formed_checker_inP {n : Nat} (c : Code (n+1)) :
    ∃ f : Word → Bool, inP (fun w => f w = true) ∧
      ∀ (x : Args n) (w : Word),
        f (encodeSD (paramWord x) w) = true ↔ evalCode c (push (decodeBits w) x) = 1 := by
  obtain ⟨f,hf,he⟩ := formed_checker_BRep c
  exact ⟨f,native_BRep_inP f hf,he⟩

#print axioms envFromSD_rep
#print axioms envFromSD_exact
#print axioms formed_checker_BRep
#print axioms native_BRep_inP
#print axioms formed_checker_inP
end
end ATG.PaperII.PhysicalFormedVerifier2437
