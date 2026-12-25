import PaperIIBinaryCNTerm1071
import PaperIIBinaryCNBase1071

namespace ATG.PaperII.BinaryCNGates1071
open ATG.PaperII.BinaryCNShift1071 ATG.PaperII.BinaryCNCompare1071 ATG.PaperII.BinaryCNTerm1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVBase
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1000000

def gateCapCode : Code 2 (SS 2) .str :=
  .comp (cand (.bit (.var 0) (.var 1)) (cneg (cmsubst (cweakSub .num) gtForm))) (.sizeVar 0)

theorem gateCap_exact (a b:Nat):
    (realizeCode gateCapCode).run ![str a,str b]=str (ATG.BinaryPVFormation.capValue a b) := by
  apply Subtype.ext
  apply canon_ext ((realizeCode gateCapCode).run _).property (str _).property
  intro j
  change rawBit j ((comp _ _).run _).val ↔ _
  rw [eq537]
  have he : predicate (realizeMatrix (cand (.bit (.var 0) (.var 1)) (cneg (cmsubst (cweakSub .num) gtForm)))) j ![str a,str b] ↔ rawBit j a.bits ∧ ¬ b<a := by
    unfold predicate
    rw [sat_and,sat_neg,realize_cmsubst]
    rw [eval_msubst]
    have henv : (fun j' : Fin 2 => eval (extend j (![str a,str b] : Env (SS 2))) (realizeTerm (cweakSub (ctx:=SS 2) .num j'))) = ![str a,str b] := by
      funext j'; rfl
    rw [henv]
    rw [gt_exact]
    simp only [realizeMatrix,eval_bit,realizeTerm,eval]
    rfl
  rw [he]
  by_cases h:a≤b
  · rw [ATG.BinaryPVFormation.capValue,if_pos h]
    change _ ↔ rawBit j a.bits
    exact ⟨fun h=>h.2.1,fun hb=>⟨rawBit_lt hb,hb,by omega⟩⟩
  · rw [ATG.BinaryPVFormation.capValue,if_neg h]
    change _ ↔ rawBit j (Nat.bits 0)
    simp [rawBit,show b<a by omega]

def chooseCode : Code 3 (SS 3) .str :=
  .comp (cneg (cand
    (cneg (cand (.bit zT (.var 1)) (.bit (.var 0) (.var 3))))
    (cneg (cand (cneg (.bit zT (.var 1))) (.bit (.var 0) (.var 2)))))) (.add (.sizeVar 1) (.sizeVar 2))

theorem choose_exact (v a b:Nat):
    (realizeCode chooseCode).run ![str v,str a,str b]=str (if v%2=1 then b else a) := by
  apply Subtype.ext
  apply canon_ext ((realizeCode chooseCode).run _).property (str _).property
  intro j
  change rawBit j ((comp _ _).run _).val ↔ _
  rw [eq537]
  unfold predicate
  rw [sat_neg,sat_and,sat_neg,sat_neg,sat_and,sat_and,sat_neg]
  simp only [realizeMatrix,eval_bit,realizeTerm,eval]
  change (j<a.bits.length+b.bits.length ∧ ¬(¬(rawBit 0 v.bits∧rawBit j b.bits)∧¬(¬rawBit 0 v.bits∧rawBit j a.bits))) ↔ _
  rw [rawBit_numeric]
  simp only [msp,Nat.pow_zero,Nat.div_one]
  by_cases h:v%2=1
  · rw [if_pos h]
    change _ ↔ rawBit j b.bits
    have hb : rawBit j b.bits → j<a.bits.length+b.bits.length := fun hb=>(rawBit_lt hb).trans_le (by omega)
    tauto
  · rw [if_neg h]
    change _ ↔ rawBit j a.bits
    have ha : rawBit j a.bits → j<a.bits.length+b.bits.length := fun ha=>(rawBit_lt ha).trans_le (by omega)
    tauto

#print axioms gateCap_exact
#print axioms choose_exact
end
end ATG.PaperII.BinaryCNGates1071
