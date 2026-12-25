import PaperIISourceOldBounded1069
import PaperIOrdinaryPointwise

/-! Exact old ordinary SAT verifier graph on every represented canonical
source quotient pair, not merely standard existential equivalence. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceOrdinaryVerifier1069
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.ActualOldLanguageReduct1068 ATG.PaperII.MarkedTypedBridge
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVFormedPower ATG.GrammarVPVBoundedCompiler
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.PrefixVerifier
abbrev Bits:=PaperI.Native.Bits
noncomputable section

def binding:Binding (fun _:Fin 2=>Ty.str) where
  num _:=.zero
  str i:=if i=0 then 0 else 1
  strType _:=rfl

theorem std_marked_verify (F A:Car .str):
    RawParser.verify F.val A.val=true↔markedVerify F A:=by
  constructor
  · intro h
    obtain ⟨a,ha,f,hf,hv⟩:=(RawParser.verify_iff _ _).mp h
    have hF:F.val≠[]:=by rw [←hf];simp [encodeCNF]
    have hA:A.val≠[]:=by rw [←ha];simp [PaperI.Native.mark]
    refine ⟨hF,hA,?_⟩
    unfold DynamicLCC.rawV
    rw [show PaperI.Native.mark (rawOf F)=F.val from congrArg Subtype.val (marked_raw F hF),
      show PaperI.Native.mark (rawOf A)=A.val from congrArg Subtype.val (marked_raw A hA)]
    exact h
  · rintro ⟨hF,hA,h⟩
    unfold DynamicLCC.rawV at h
    rw [show PaperI.Native.mark (rawOf F)=F.val from congrArg Subtype.val (marked_raw F hF),
      show PaperI.Native.mark (rawOf A)=A.val from congrArg Subtype.val (marked_raw A hA)] at h
    exact h

theorem std_formula_verify (F A:Car .str):
    Eval PaperI.NativeFormula.listModel (fun _=>PaperI.NativeFormula.listModel.zero)
      (rawInputs PaperI.NativeFormula.listModel F.val A.val) ordinaryRawVerifierFormula↔markedVerify F A:=by
  have he:=PaperI.PrefixStandard.std_evalI (fun _=>ATG.StandardV0.stdCanonical.zero)
    (rawInputs ATG.StandardV0.stdCanonical F A) ordinaryRawVerifierFormula
  have hs:(fun i=>(rawInputs ATG.StandardV0.stdCanonical F A i).val)=
      rawInputs PaperI.NativeFormula.listModel F.val A.val:=by
    funext i;by_cases hi:i=0 <;> simp [rawInputs,hi]
  rw [hs] at he
  exact he.symm.trans ((PaperI.OrdinaryPointwise.ordinary_pointwise F A).trans (std_marked_verify F A))

theorem old_verifier_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (F A:TRep U g .str):
    Eval (oldModel U g cl) (fun _=>(oldModel U g cl).zero)
      (rawInputs (oldModel U g cl) (qrep F.1 F.2) (qrep A.1 A.2)) ordinaryRawVerifierFormula↔
      U.mem (fun x=>markedVerify (F.1 x) (A.1 x)):=by
  let r:REnv U g (fun _:Fin 2=>Ty.str):=![F,A]
  have hn:numEnv U g cl binding r=fun _=>(oldModel U g cl).zero:=by
    funext i
    rw [numEnv_eval]
    exact numTerm_exact (model U g cl) (qen r) (fun _=>zT) (fun j=>stringTerm binding j) .zero
  have hs:strEnv U g cl binding r=rawInputs (oldModel U g cl) (qrep F.1 F.2) (qrep A.1 A.2):=by
    funext i
    by_cases hi:i=0
    · subst i;rfl
    · simp only [strEnv,strRep,binding,stringVal,rawInputs,hi,if_false]
      apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
      apply U.mono _ U.whole
      intro x _
      change (r (if i=0 then 0 else 1)).1 x=A.1 x
      rw [if_neg hi]
      rfl
  rw [←hn,←hs]
  refine (old_bounded_coord U g cl ordinaryRawVerifierFormula binding r).trans ?_
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · have he:oldStr binding (fun j=>(r j).1 x)=rawInputs PaperI.NativeFormula.listModel (F.1 x).val (A.1 x).val:=by
      funext i
      by_cases hi:i=0
      · subst i;rfl
      · change ((r (if i=0 then 0 else 1)).1 x).val = (if i=0 then (F.1 x).val else (A.1 x).val)
        rw [if_neg hi,if_neg hi]
        rfl
    rw [he] at hx
    exact (std_formula_verify _ _).mp hx
  · have he:oldStr binding (fun j=>(r j).1 x)=rawInputs PaperI.NativeFormula.listModel (F.1 x).val (A.1 x).val:=by
      funext i
      by_cases hi:i=0
      · subst i;rfl
      · change ((r (if i=0 then 0 else 1)).1 x).val = (if i=0 then (F.1 x).val else (A.1 x).val)
        rw [if_neg hi,if_neg hi]
        rfl
    rw [he]
    exact (std_formula_verify _ _).mpr hx

#print axioms std_marked_verify
#print axioms std_formula_verify
#print axioms old_verifier_coord
end
end ATG.PaperII.SourceOrdinaryVerifier1069
