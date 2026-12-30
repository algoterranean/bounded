import LocalFrame2685
namespace ATG.PAResearch.L2685
open Primrec ATG.PAResearch.L2677
theorem numericProof_PR_of_line (H:Primrec₂ checkLine):Primrec₂ numericProof:=by
  apply Primrec₂.mk
  have hn:=checkNumeric_PR (codeStep_PR_of_line H)
  exact (hn.comp ((Primrec.ofNat (List Line)).comp fst) snd).of_eq (by
    intro p
    simp [numericProof])
#print axioms numericProof_PR_of_line
end ATG.PAResearch.L2685
