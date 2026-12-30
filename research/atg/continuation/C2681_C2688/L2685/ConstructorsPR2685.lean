import FormulaPR2685
import NumericChecker2677
namespace ATG.PAResearch.L2685
open PNP.Meta.PA Primrec
open ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2669

theorem term_encode_PR:Primrec gnumTerm:=Primrec.encode
theorem form_encode_PR:Primrec gnumDF:=Primrec.encode
theorem term_decode_PR:Primrec decodeTerm:=Primrec.decode
theorem form_decode_PR:Primrec decodeDF:=Primrec.decode
theorem var_PR:Primrec PATerm.var:=Primrec.encode_iff.mp (tagU_PR 0)
theorem succ_PR:Primrec PATerm.succ:=Primrec.encode_iff.mp ((tagU_PR 2).comp term_encode_PR)
theorem add_PR:Primrec₂ PATerm.add:=
  Primrec₂.encode_iff.mp ((tagB_PR 3).comp (term_encode_PR.comp fst) (term_encode_PR.comp snd)).to₂
theorem mul_PR:Primrec₂ PATerm.mul:=
  Primrec₂.encode_iff.mp ((tagB_PR 4).comp (term_encode_PR.comp fst) (term_encode_PR.comp snd)).to₂
theorem eq_PR:Primrec₂ DFormula.eq:=
  Primrec₂.encode_iff.mp ((tagB_PR 0).comp (term_encode_PR.comp fst) (term_encode_PR.comp snd)).to₂
theorem imp_PR:Primrec₂ DFormula.imp:=
  Primrec₂.encode_iff.mp ((tagB_PR 1).comp (form_encode_PR.comp fst) (form_encode_PR.comp snd)).to₂
theorem neg_PR:Primrec DFormula.neg:=Primrec.encode_iff.mp ((tagU_PR 2).comp form_encode_PR)
theorem all_PR:Primrec DFormula.all:=Primrec.encode_iff.mp ((tagU_PR 3).comp form_encode_PR)
theorem ex_PR:Primrec DFormula.ex:=Primrec.encode_iff.mp ((tagU_PR 4).comp form_encode_PR)

#print axioms term_decode_PR
#print axioms form_decode_PR
#print axioms var_PR
#print axioms add_PR
#print axioms eq_PR
#print axioms imp_PR
#print axioms all_PR
end ATG.PAResearch.L2685
