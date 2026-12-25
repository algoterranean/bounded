import PaperINativeSATSolve
import PaperIOrdinaryVerifier

/-! Exact correct native terminal decision of the ordinary executable
raw parser on every literally encoded CNF. The one outstanding
old-language interface is explicitly isolated: arbitrary-model-valid
standard words must decode to such CNFs, and their bounded old-language
ordinary verifier must agree with that parser. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace PaperI.NativeSATStandardBridge
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATClauseRun PaperI.NativeSATSolve
open PaperI.StandardUDec PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax PaperI.AdviceGrant
open ATG.PaperII
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.CanonicalStrings
open scoped Classical
noncomputable section

theorem assignmentTrue_body (a : Bits) (f : CNF) :
    assignmentTrue a f=true↔Selector.bodyTrue f a := by
  simp [assignmentTrue,clauseTrue,Selector.bodyTrue,List.all_eq_true,List.any_eq_true]

theorem paddedSAT_semantic (f : CNF) :
    PaddedSAT f↔∃ a : Bits,semanticVerify f a=true := by
  have hW : formulaWidth f≤(formulaBits f).length := by
    have h:=RawParser.formulaWidth_bound f
    change formulaWidth f+1≤(formulaBits f++[true]).length at h
    simp only [List.length_append,List.length_singleton] at h
    omega
  constructor
  · rintro ⟨a,hlen,hbody⟩
    exact ⟨a.take (formulaWidth f),Selector.restrict_verifies f a (by omega)
      ((assignmentTrue_body a f).mp hbody)⟩
  · rintro ⟨a,ha⟩
    obtain ⟨hlen,hbody⟩:=(Selector.semantic_iff f a).mp ha
    let b:=a++List.replicate ((formulaBits f).length-a.length) false
    have hb : b.length=(formulaBits f).length := by
      simp [b];omega
    refine ⟨b,hb,(assignmentTrue_body b f).mpr ?_⟩
    intro c hc
    obtain ⟨l,hl,htrue⟩:=hbody c hc
    have hj : l.zeroBasedName<a.length := by rw [hlen];exact Selector.literal_lt_width hc hl
    have he : litTrue b l=litTrue a l := by
      unfold b litTrue
      rw [List.getElem?_append_left hj]
    exact ⟨l,hl,he.trans htrue⟩

theorem paddedSAT_raw_parser (f : CNF) :
    PaddedSAT f↔∃ a : Bits,RawParser.verify (mark (formulaBits f)) (mark a)=true := by
  rw [paddedSAT_semantic]
  apply exists_congr
  intro a
  have he : mark (formulaBits f)=encodeCNF f := rfl
  rw [he,RawParser.verify,RawParser.parse_complete,show RawParser.stripMarker (mark a)=some a from (RawParser.stripMarker_iff _ _).mpr rfl]

theorem native_actual_parser_terminal (f : CNF) (v : Bool)
    (hv:v=true↔∃ a : Bits,RawParser.verify (encodeCNF f) (mark a)=true) :
    NativeFirst nativeCode (formulaBits f) v :=
  native_solve_terminal f v (hv.trans (paddedSAT_raw_parser f).symm)

def stdNativeWord : stdCanonical.Str := ⟨nativeWord,by
  have hp:=native_parses
  obtain ⟨body,h,_⟩:=parseMarked_exact hp
  rw [h];exact marked_canon _⟩

theorem std_native_valid : ValidDecCodeI stdCanonical stdNativeWord :=
  std_legal_code native_parses

theorem std_native_encoded_terminal (f : CNF) (V : stdCanonical.Str) (hf:V.val=encodeCNF f) (v : Bool)
    (hv:v=true↔∃ a : Bits,RawParser.verify (encodeCNF f) (mark a)=true) :
    TerminalI stdCanonical v stdNativeWord V := by
  have hp : parseMarked .decision stdNativeWord.val=some nativeCode := native_parses
  have hF : V.val=mark (formulaBits f) := hf
  apply (std_terminal_exact (E:=stdNativeWord) (V:=V) (C:=nativeCode) (raw:=formulaBits f) hp hF v).mpr
  exact native_actual_parser_terminal f v hv

/-- Remaining purely standard finite parsing/verification representation
interface, not a native execution or complexity assumption. -/
def OrdinaryParserExact : Prop :=
  ∀ V : stdCanonical.Str,RawValidI stdCanonical V→
    ∃ f : CNF,V.val=encodeCNF f ∧
      (OrdinarySatI stdCanonical V↔∃ a : Bits,RawParser.verify V.val (mark a)=true)

theorem standard_ordinary_UDec_of_parser (h:OrdinaryParserExact)
    (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s OrdinaryUDecFormula := by
  apply (OrdinaryUDecFormula_sem _ std_satisfies_V0 _ _).mpr
  refine ⟨stdNativeWord,std_native_valid,?_⟩
  intro V hV
  obtain ⟨f,hf,hSat⟩:=h V hV
  by_cases hs:OrdinarySatI stdCanonical V
  · left
    refine ⟨std_native_encoded_terminal f V hf true ?_,hs⟩
    rw [←hf]
    exact ⟨fun _=>hSat.mp hs,fun _=>rfl⟩
  · right
    refine ⟨std_native_encoded_terminal f V hf false ?_,hs⟩
    rw [←hf]
    exact ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>False.elim (hs (hSat.mpr h))⟩

#print axioms assignmentTrue_body
#print axioms paddedSAT_semantic
#print axioms paddedSAT_raw_parser
#print axioms native_actual_parser_terminal
#print axioms std_native_valid
#print axioms std_native_encoded_terminal
#print axioms standard_ordinary_UDec_of_parser
end
end PaperI.NativeSATStandardBridge
