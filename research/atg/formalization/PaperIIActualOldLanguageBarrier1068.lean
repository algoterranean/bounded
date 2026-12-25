import PaperIIActualOldLanguageFormula1068
import PaperIIFormedVerifierName

/-! The actual literal SAT certificate sentence is not itself a formula
of the old arithmetic signature. This is a syntactic statement only,
not a denial that a genuinely proved definitional translation can exist. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace ATG.PaperII.ActualOldLanguageReduct1068
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVTextbookSyntax ATG.PaperII.LiteralNativeSentence
open ATG.PaperII.FormedVerifierName
noncomputable section

def primitive : {k:Nat}→{ctx:Fin k→Ty}→{s:Ty}→Code k ctx s→Prop
  | _,_,_,.zero=>True
  | _,_,_,.one=>True
  | _,_,_,.plus=>True
  | _,_,_,.times=>True
  | _,_,_,.len=>True
  | _,_,_,.pd=>False
  | _,_,_,.fSE=>False
  | _,_,_,.comp ..=>False
  | _,_,_,.mini ..=>False
  | _,_,_,.recursion ..=>False

def oldTerm : {k:Nat}→{ctx:Fin k→Ty}→{s:Ty}→CTerm k ctx s→Prop
  | _,_,_,@CTerm.var k ctx j=>True
  | _,_,_,@CTerm.app k n ctx arg s f t=>primitive f ∧ ∀ j,oldTerm (t j)
def oldFormula : {k:Nat}→{ctx:Fin k→Ty}→CNFormula ctx→Prop
  | _,_,.top=>True
  | _,_,.bot=>True
  | _,_,.equal a b=>oldTerm a ∧ oldTerm b
  | _,_,.le a b=>oldTerm a ∧ oldTerm b
  | _,_,.bit a b=>oldTerm a ∧ oldTerm b
  | _,_,.neg p=>oldFormula p
  | _,_,.and p q=>oldFormula p∧oldFormula q
  | _,_,.or p q=>oldFormula p∧oldFormula q
  | _,_,.all _ p=>oldFormula p
  | _,_,.ex _ p=>oldFormula p

theorem actual_valid_nonprimitive : ¬primitive nativeNames.validCode:=by
  change ¬False
  exact id

theorem actual_verifier_nonprimitive : ¬primitive nativeNames.verifierCode:=by
  change ¬False
  exact id

theorem actual_terminal_nonprimitive (b:Bool): ¬primitive (nativeNames.terminalCode b):=by
  change ¬False
  exact id

theorem literalTotal_not_old : ¬oldFormula (literalTotal nativeNames):=by
  intro h
  change ((primitive nativeNames.validCode ∧ _) ∧ _) ∧ _ at h
  exact actual_valid_nonprimitive h.1.1.1

/-! In particular the same printed expanded sentence cannot be treated as
a bare old-language sentence by theory-set monotonicity. A relation-graph
elimination with proof/model adequacy in both polarities is additional. -/
theorem literalNegTotal_not_old : ¬oldFormula (.neg (literalTotal nativeNames)):=
  literalTotal_not_old

#print axioms actual_valid_nonprimitive
#print axioms actual_verifier_nonprimitive
#print axioms actual_terminal_nonprimitive
#print axioms literalTotal_not_old
#print axioms literalNegTotal_not_old
end
end ATG.PaperII.ActualOldLanguageReduct1068
