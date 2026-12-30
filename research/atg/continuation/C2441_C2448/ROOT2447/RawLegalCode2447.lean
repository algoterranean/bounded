import PaperIIOldBoundedCompiler
import PaperIISourceCNComplete
import PaperIOrdinaryRawSemantic
import PaperIStandardGrammarConverse
import PaperIIActualTrim2442
import PaperIIForwardActual2442
import OrdinaryDecision2438

/-! Actual formed Boolean legality of the historical raw SAT parser.
Compile its checked old bounded formula via the native CN compiler,
then the actual native→ordinary machine simulation, then the checked
ordinary P→formed code. This supplies a genuine legal-row filter
for fixed numerical advice roster generation. -/
namespace ATG.AdviceNative2431
open ATG.PaperII ATG.PaperII.OldBoundedCompiler
open ATG.PaperII.SourceCNComplete ATG.PaperII.SourceUniformFormation
open ATG.PaperII.SourceNativeEnv ATG.PaperII.PCMKernelClosure
open ATG.PaperII.PCMWordCompFull ATG.PaperII.PCMBooleanComp ATG.PaperII.PCMRecordHeadStep
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings
open PaperI.Native PaperI.ActualDecisionSyntax PaperI.PrefixVerifier
open PaperI.NativeFormula PNP.Complexity
noncomputable section
set_option maxHeartbeats 1600000

def legalBinding : Binding (fun _ : Fin 1=>Ty.str) where
  num _:=.zero
  str _:=0
  strType _:=rfl

theorem valid_raw_standard (F : stdCanonical.Str) :
    Eval stdCanonical (fun _=>stdCanonical.zero) (fun _=>F) rawValidCNFFormula ↔
      (RawParser.parse F.val).isSome=true := by
  rw [rawValidCNFFormula_semI stdCanonical std_satisfies_V0]
  constructor
  · intro h
    obtain ⟨N,f,_,_,_,_,hf⟩:=PaperI.OrdinaryRawSemantic.recover_valid F h
    rw [hf,RawParser.parse_complete]
    rfl
  · intro h
    cases hf : RawParser.parse F.val with
    | none => simp [hf] at h
    | some f =>
      exact PaperI.StandardGrammarConverse.encoded_raw_valid F f (RawParser.parse_sound hf).symm

def legalInput (w : Word) : Word := mark (pairRaw (trim w) [true])
theorem legalInput_rep : WRep legalInput := by
  unfold legalInput
  exact wordComp mark _ PCMMarker.marker_rep
    (PCMPairFull.pair _ _ ActualTrim2442.actual_trim_rep (ProducerBasic.const_rep [true]))

theorem legalInput_exact (w : Word) (hw : Canon w) :
    legalInput w = encodeEnv (arg:=fun _ : Fin 1=>Ty.str) (fun _ : Fin 1=> (⟨w,hw⟩ : Car .str)) := by
  simp [legalInput,trim_of_canon w hw,encodeEnv,encodeCar,ConePack.encode,mark_pairRaw]

theorem rawLegal_P : ∃ f : Word→Bool, inP (fun w=>f w=true) ∧
    ∀ w, Canon w→(f w=true↔(RawParser.parse w).isSome=true) := by
  obtain ⟨g,hg,he⟩ := code_uniform nativeKernels (formulaCode legalBinding rawValidCNFFormula)
  let f : Word→Bool := fun w=>eqW g (fun _=>[true]) (legalInput w)
  have hf : BRep f :=
    boolComp _ _ (eqW_rep g (fun _=>[true]) hg (ProducerBasic.const_rep [true])) legalInput_rep
  refine ⟨f,ForwardStages2442.bool_rep_inP hf,?_⟩
  intro w hw
  let a : Env (fun _ : Fin 1=>Ty.str) := fun _=>⟨w,hw⟩
  change eqW g (fun _=>[true]) (legalInput w)=true ↔ _
  rw [eqW_exact,legalInput_exact w hw,he]
  change List.replicate ((realizeCode (formulaCode legalBinding rawValidCNFFormula)).run a) true = [true] ↔ _
  have hlen : ∀ z : Nat, List.replicate z true=[true] ↔ z=1 := by
    intro z
    constructor
    · intro h
      simpa using congrArg List.length h
    · intro h; subst z; rfl
  rw [hlen,formulaCode_exact]
  have hs : oldStr legalBinding a = (fun _=>w) := by funext j; rfl
  have hn : oldNum legalBinding a = (fun _=>listModel.zero) := by funext j; rfl
  rw [hs,hn,←valid_raw_standard ⟨w,hw⟩]
  exact (PaperI.PrefixStandard.std_evalI (fun _=>stdCanonical.zero) (fun _=>⟨w,hw⟩) rawValidCNFFormula).symm

theorem rawLegal_formed : ∃ c : ATG.BinaryPVFormation.Code 1, ∀ x : Nat,
    ATG.BinaryPVFormation.evalCode c (fun _=>x)≤1 ∧
    (ATG.BinaryPVFormation.evalCode c (fun _=>x)=1 ↔ (RawParser.parse x.bits).isSome=true) := by
  obtain ⟨f,⟨k,tm,hd,p,hp⟩,hf⟩:=rawLegal_P
  let a : ATG.BinaryPVFormation.Term 1 := ATG.BinaryPVBaseAxioms.add
    (ATG.BinaryPVBaseAxioms.sh (.var 0) ATG.BinaryPVBaseAxioms.one) (.var 0)
  refine ⟨ATG.C2438.decisionCode tm p a,fun x=>?_⟩
  have ha : ATG.BinaryPVFormation.evalTerm a (fun _=>x)=ATG.C2438.markNum x.bits := by
    change 2^(x.size*Nat.size 1)+x=_
    rw [Nat.size_one,Nat.mul_one]
    have hh := ATG.C2438.markAppend x.bits []
    simp only [List.append_nil,show ATG.C2438.markNum []=1 by decide,Nat.mul_one,ATG.BinaryPVCut.decode_bits] at hh
    rw [hh,Nat.add_comm,Nat.size_eq_bits_len]
  obtain ⟨hb,he⟩:=ATG.C2438.decisionCode_exact tm p hp a (fun _=>x) x.bits ha
  exact ⟨hb,he.trans ((hd x.bits).2.trans (hf x.bits (ATG.BinaryPVCut.bits_canon x)))⟩

#print axioms valid_raw_standard
#print axioms legalInput_rep
#print axioms rawLegal_P
#print axioms rawLegal_formed
end
end ATG.AdviceNative2431
