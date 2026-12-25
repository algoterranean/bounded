import PaperIILiteralStandardSeparation
/-! The literal nonproof/independence theorem with validity and both
terminal symbols actually instantiated as intrinsic formed codes.
Only the actual SAT verifier's formed name and standard semantic
equivalence are still explicit naming obligations. -/
namespace ATG.PaperII.NativeNamesAssembly
open ATG.PaperII ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.FormedTerminalNames ATG.PaperII.FormedValidName
open ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.LiteralStandardSeparation
open ATG.PaperII.StandardNativeDecision ATG.PaperII.LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVSchemes
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
open ATG.TwoSorted
noncomputable section

abbrev VCtx : Fin 2→Ty := fun _=>Ty.str

def assemble (V : Code 2 VCtx Ty.num)
    (hV:∀ x,(realizeCode V).run x=1↔markedVerify (x 0) (x 1)) : NativeNames where
  validCode := formedValid
  verifierCode := V
  terminalCode := formedTerminal
  valid_exact := by
    intro x
    have he:x=(![x 0]:Fin 1→Car .str):=by funext j; fin_cases j; rfl
    conv_lhs=>rw [he]
    exact formed_valid_exact (x 0)
  verifier_exact := hV
  terminal_exact := formed_terminal_exact

/-- Concrete standard old-language compiler route to the sole remaining
named verifier operation. Both physical input strings are retained. -/
def verifierBinding : Binding VCtx where
  num _:=.zero
  str i:=if i=0 then 0 else 1
  strType _:=rfl

def verifierFromFormula (p : ATG.TwoSorted.Formula) : Code 2 VCtx Ty.num :=
  formulaCode verifierBinding p

theorem verifierFromFormula_exact (p : ATG.TwoSorted.Formula) (x : Env VCtx) :
    (realizeCode (verifierFromFormula p)).run x=1 ↔
      Eval PaperI.NativeFormula.listModel (fun _=>(0 : Nat))
        (fun i=>if i=0 then (x 0).val else (x 1).val) p := by
  rw [verifierFromFormula,formulaCode_exact]
  have hn:oldNum verifierBinding x=(fun _=>(0 : Nat)):=rfl
  have hs:oldStr verifierBinding x=(fun i=>if i=0 then (x 0).val else (x 1).val):=by
    funext i
    by_cases h:i=0
    · subst i; rfl
    · rw [if_neg h]
      change (stringVal verifierBinding x i).val=_
      rw [stringVal_at _ _ _ 1 (by simp [verifierBinding,h]) rfl]
  rw [hn,hs]

def ExactVerifierFormula (p : ATG.TwoSorted.Formula) : Prop :=
  ∀ x : Env VCtx,
    Eval PaperI.NativeFormula.listModel (fun _=>(0 : Nat))
      (fun i=>if i=0 then (x 0).val else (x 1).val) p ↔ markedVerify (x 0) (x 1)

def namesFromFormula (p : ATG.TwoSorted.Formula) (hp:ExactVerifierFormula p) : NativeNames :=
  assemble (verifierFromFormula p) (fun x=>(verifierFromFormula_exact p x).trans (hp x))

theorem literal_independence_from_verifier (V : Code 2 VCtx Ty.num)
    (hV:∀ x,(realizeCode V).run x=1↔markedVerify (x 0) (x 1))
    (P : Problem) (cc : CanonicalClosure P) (mc : MarkerClosed P.U P.g)
    (cl : CNClosed P.U P.g) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal (assemble V hV)) ∧
    ¬Provable LiteralVPV (.neg (literalTotal (assemble V hV))) :=
  literal_two_sided (assemble V hV) P cc mc cl hn

theorem literal_independence_from_old_formula (p : ATG.TwoSorted.Formula) (hp:ExactVerifierFormula p)
    (P : Problem) (cc : CanonicalClosure P) (mc : MarkerClosed P.U P.g)
    (cl : CNClosed P.U P.g) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal (namesFromFormula p hp)) ∧
    ¬Provable LiteralVPV (.neg (literalTotal (namesFromFormula p hp))) :=
  literal_two_sided (namesFromFormula p hp) P cc mc cl hn

#print axioms verifierFromFormula_exact
#print axioms literal_independence_from_verifier
#print axioms literal_independence_from_old_formula
end
end ATG.PaperII.NativeNamesAssembly
