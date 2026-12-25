import GrammarWidth

/-! The three actual MSB fields in every arbitrary literal rule record
are now certified by the checked bounded field matrices. -/
namespace ATG.GrammarRecordCheck
open ATG.GrammarRecords ATG.GrammarField ATG.GrammarWidth
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings

local instance (i : Nat) (R : List Bool) : Decidable (rawBit i R) := by
  unfold rawBit
  infer_instance

def FieldCertificate (q w o v : Nat) (G : List Bool) : Prop :=
  ∃ C : List Bool,Canon C ∧ C.length≤(w+1)*(q+1) ∧
    Eval stdModel (ATG.GrammarField.numEnv q w o v) (strEnv G C) fieldMatrix

theorem fieldCertificate_correct (q w o v : Nat) (G : List Bool) :
    FieldCertificate q w o v G ↔
      o+w≤G.length ∧ pval G o w=v ∧ v≤q :=
  fieldMatrix_exists_iff q w o v G

def RuleCertificate (q : Nat) (R : List Bool) : Rule → Prop
  | .terminal a t =>
    R.length=ruleWidth q ∧ ¬rawBit 0 R ∧
    a<q ∧ FieldCertificate q (width q) 1 a R ∧
    FieldCertificate q (width q) (1+width q) 0 R ∧
    FieldCertificate q (width q) (1+2*width q) 0 R ∧
    R[1+3*width q]?.getD false=t
  | .binary a b c =>
    R.length=ruleWidth q ∧ rawBit 0 R ∧
    a<q ∧ b<q ∧ c<q ∧ FieldCertificate q (width q) 1 a R ∧
    FieldCertificate q (width q) (1+width q) b R ∧
    FieldCertificate q (width q) (1+2*width q) c R ∧
    ¬rawBit (1+3*width q) R

theorem decodeRule_view (q : Nat) (R : List Bool) :
    decodeRule q R =
      if R.length ≠ ruleWidth q then none else
      if rawBit 0 R then
        if pval R 1 (width q)<q ∧ pval R (1+width q) (width q)<q ∧
          pval R (1+2*width q) (width q)<q ∧ ¬rawBit (1+3*width q) R
        then some (.binary (pval R 1 (width q)) (pval R (1+width q) (width q))
          (pval R (1+2*width q) (width q))) else none
      else
        if pval R 1 (width q)<q ∧ pval R (1+width q) (width q)=0 ∧
          pval R (1+2*width q) (width q)=0
        then some (.terminal (pval R 1 (width q)) (R[1+3*width q]?.getD false)) else none := by
  classical
  unfold decodeRule rawBit pval
  simp only [List.drop_drop,List.head?_eq_getElem?,List.getElem?_drop,Nat.add_zero,Nat.zero_add]
  have h2 : 1+width q+width q=1+2*width q := by omega
  have h3 : 1+width q+width q+width q=1+3*width q := by omega
  rw [h3,h2]
  split_ifs <;> simp_all <;> omega

theorem decodeRule_certificate (q : Nat) (R : List Bool) (r : Rule) :
    decodeRule q R=some r ↔ RuleCertificate q R r := by
  classical
  rw [decodeRule_view]
  have hwidth := width q
  cases r <;> unfold RuleCertificate <;> simp only [fieldCertificate_correct]
  all_goals
    by_cases hl : R.length=ruleWidth q
    · have h1 : 1+width q≤ruleWidth q := by unfold ruleWidth; omega
      have h2 : 1+width q+width q≤ruleWidth q := by unfold ruleWidth; omega
      have h3 : 1+2*width q+width q≤ruleWidth q := by unfold ruleWidth; omega
      simp only [hl,ne_self_iff_false,if_false,true_and,h1,h2,h3]
      by_cases htag : rawBit 0 R
      · simp only [htag,if_true,not_true,false_and,true_and]
        split <;> simp_all <;> grind
      · simp only [htag,if_false,not_false_eq_true,true_and,false_and]
        split <;> simp_all <;> grind
    · simp [hl]

#print axioms fieldCertificate_correct
#print axioms decodeRule_view
#print axioms decodeRule_certificate
end ATG.GrammarRecordCheck
