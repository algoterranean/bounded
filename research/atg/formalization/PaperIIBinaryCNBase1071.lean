import BinaryPVGrammarBits
import GrammarVPVFormedCYK

namespace ATG.PaperII.BinaryCNBase1071
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.CanonicalStrings
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes
noncomputable section
abbrev BitsArg (n:Nat) : Fin n→Ty := fun _=>Ty.str
def args {n:Nat}(x:Args n) : Env (BitsArg n) := fun j=>⟨(x j).bits,bits_canon _⟩
def Rep {n:Nat}(c:ATG.BinaryPVFormation.Code n)(d:ATG.GrammarVPVFormation.Code n (BitsArg n) .str) : Prop :=
  ∀ x, ((ATG.GrammarVPVFormation.realizeCode d).run (args x)).val=(evalCode c x).bits
theorem args_surjective (n:Nat) : Function.Surjective (@args n) := by
  intro x
  refine ⟨fun j=>decodeBits (x j).val,?_⟩
  funext j
  exact Subtype.ext (decode_canon_bits _ (x j).property)
theorem arg_decode {n:Nat}(x:Args n)(j:Fin n) : decodeBits (args x j).val=x j := decode_bits _
#print axioms args_surjective
#print axioms arg_decode
end
end ATG.PaperII.BinaryCNBase1071
