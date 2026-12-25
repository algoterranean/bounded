import BinaryPVCNCompiler
import BinaryPVNamedPowerExact

/-! Actual binary formed name for the entire raw grammar validity and
CYK decision. Their numeric Boolean outputs agree with the original
existing standard executable algorithms on every canonical binary word. -/
namespace ATG.BinaryPVNamedGrammar
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.BinaryPVSortedRep ATG.BinaryPVCNCompiler ATG.BinaryPVNamedPower ATG.BinaryPVNamedPowerExact
open ATG.BinaryPVCompare ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarCYKAlgorithm
open ATG.GrammarRecords ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 1200000

def validBinary:Code 1:=
  .compose (len (.app (compileCode ATG.GrammarVPVFormedValid.validCode) Term.var))
def cykBinary:Code 2:=
  .compose (len (.app (compileCode ATG.GrammarVPVFormedRawCYK.rawCYKCode) Term.var))

theorem validBinary_exact (a:Nat):
    evalCode validBinary ![a]=bnum ((decodeGrammar a.bits).isSome):=by
  have h:=compileCode_rep ATG.GrammarVPVFormedValid.validCode ![a]
  let G:Str:=⟨a.bits,bits_canon a⟩
  have he:decodeEnv (fun _ : Fin 1=>Ty.str) ![a]= ![G]:=by
    funext j;rw [Fin.eq_zero j];rfl
  rw [he,ATG.GrammarVPVFormedValid.validCode_correct] at h
  have hv:(fun j:Fin 1=>evalTerm (Term.var j) ![a])= ![a]:=rfl
  change (evalCode (compileCode ATG.GrammarVPVFormedValid.validCode) (fun j=>evalTerm (Term.var j) ![a])).size=_
  rw [hv]
  exact h

theorem cykBinary_exact (a b:Nat):
    evalCode cykBinary ![a,b]=bnum (cykMember a.bits b.bits (b.bits.length-1)):=by
  have h:=compileCode_rep ATG.GrammarVPVFormedRawCYK.rawCYKCode ![a,b]
  let G:Str:=⟨a.bits,bits_canon a⟩
  let F:Str:=⟨b.bits,bits_canon b⟩
  have he:decodeEnv (fun _ : Fin 2=>Ty.str) ![a,b]= ![G,F]:=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he,ATG.GrammarVPVFormedRawCYK.rawCYKCode_correct] at h
  exact h

theorem powBinary_exact (a:Nat):
    evalCode rawPowerCode ![a]=bnum (power2Raw a.bits (a.bits.length-1)):=by
  have he:![a]=(fun _:Fin 1=>a):=by funext j;rw [Fin.eq_zero j];rfl
  rw [he,raw_power_value]
  cases power2Raw a.bits (a.bits.length-1) <;>rfl

#print axioms validBinary_exact
#print axioms cykBinary_exact
#print axioms powBinary_exact
end
end ATG.BinaryPVNamedGrammar
