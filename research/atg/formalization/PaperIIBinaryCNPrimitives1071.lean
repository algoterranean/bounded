import PaperIIBinaryCNBase1071
import PaperIIBinaryCNAddArithmetic1071
import BinaryPVNamedPowerExact

namespace ATG.PaperII.BinaryCNPrimitives1071
open ATG.PaperII.BinaryCNBase1071 ATG.PaperII.BinaryCNAddArithmetic1071
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas ATG.GrammarVPVBoundedCompiler
open ATG.GrammarVPVFormedPower ATG.GrammarVPVFormedCYK
open ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1000000

abbrev AC := prepend (BitsArg 2)
abbrev JC := prepend AC
abbrev KC := prepend JC

def carryForm : BFormula AC := .ex (.sizeVar 0)
  (.and (bBit (.var 0) (.var 2))
    (.and (bBit (.var 0) (.var 3))
      (.all (.sizeVar 1)
        (.or (.neg (bLt (.var 1) (.var 0)))
          (.or (bBit (.var 0) (.var 3)) (bBit (.var 0) (.var 4)))))))

def aBit : BFormula AC := bBit (.var 0) (.var 1)
def bBit' : BFormula AC := bBit (.var 0) (.var 2)
def xor3 {k:Nat}{ctx:Fin k→Ty}(a b c:BFormula ctx) : BFormula ctx :=
  .or (.and a (.and (.neg b) (.neg c)))
    (.or (.and (.neg a) (.and b (.neg c)))
      (.or (.and (.neg a) (.and (.neg b) c)) (.and a (.and b c))))

def addBound : Base (BitsArg 2) := .add (.add (.sizeVar 0) (.sizeVar 1)) .one
def addCode : Code 2 (BitsArg 2) .str := bcomp (xor3 aBit bBit' carryForm) addBound

theorem carryForm_exact (x:ATG.BinaryPVFormation.Args 2)(i:Nat) :
    bsat (extend i (args x)) carryForm ↔ carry (x 0) (x 1) i := by
  simp only [carryForm,bsat,bsat_all,bsat_or,bBit_sat,bLt_sat]
  change (∃ j < i, rawBit j (x 0).bits ∧ rawBit j (x 1).bits ∧
     ∀ k < i, ¬j < k ∨ rawBit k (x 0).bits ∨ rawBit k (x 1).bits) ↔ _
  unfold carry
  constructor
  · rintro ⟨j,hj,ha,hb,h⟩
    exact ⟨j,hj,ha,hb,fun k hk hi=>(h k hi).resolve_left (by omega)⟩
  · rintro ⟨j,hj,ha,hb,h⟩
    exact ⟨j,hj,ha,hb,fun k hi=>by by_cases hk:j < k; exact Or.inr (h k hk hi); exact Or.inl hk⟩

theorem xor3_exact {k:Nat}{ctx:Fin k→Ty}(a b c:BFormula ctx)(x:Env ctx) :
    bsat x (xor3 a b c) ↔
    (bsat x a ∧ ¬bsat x b ∧ ¬bsat x c) ∨
    (¬bsat x a ∧ bsat x b ∧ ¬bsat x c) ∨
    (¬bsat x a ∧ ¬bsat x b ∧ bsat x c) ∨
    (bsat x a ∧ bsat x b ∧ bsat x c) := by
  simp only [xor3,bsat_or,bsat]

theorem add_rep : Rep .add addCode := by
  intro x
  apply canon_ext ((realizeCode addCode).run (args x)).property (bits_canon _)
  intro i
  rw [addCode,bcomp_bit,xor3_exact,carryForm_exact]
  change (i<(x 0).bits.length+(x 1).bits.length+1 ∧ _) ↔ rawBit i (x 0+x 1).bits
  have ha : bsat (extend i (args x)) aBit ↔ rawBit i (x 0).bits := bBit_sat _ _ _
  have hb : bsat (extend i (args x)) bBit' ↔ rawBit i (x 1).bits := bBit_sat _ _ _
  rw [ha,hb,←sum_bit]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    have h1:=rawBit_lt h
    simp only [Nat.size_eq_bits_len] at h1 ⊢
    exact h1.trans_le (size_add_bound _ _)

def zeroCode : Code 0 (BitsArg 0) .str := bcomp (.atom .falsum) .zero
theorem zero_rep : Rep .zero zeroCode := by
  intro x
  apply canon_ext ((realizeCode zeroCode).run (args x)).property (bits_canon _)
  intro i
  rw [zeroCode,bcomp_bit]
  simp [bsat,ATG.BinaryPVFormation.evalCode,rawBit,Base.op,bconst]

def smashCode : Code 2 (BitsArg 2) .str :=
  bcomp (bEq (.var 0) (cmul (clen (.var 1)) (clen (.var 2))))
    (.add (.mul (.sizeVar 0) (.sizeVar 1)) .one)
theorem smash_rep : Rep .smash smashCode := by
  intro x
  apply canon_ext ((realizeCode smashCode).run (args x)).property (bits_canon _)
  intro i
  rw [smashCode,bcomp_bit,bEq_sat]
  change (i<(x 0).bits.length*(x 1).bits.length+1 ∧ i=(x 0).bits.length*(x 1).bits.length) ↔ _
  simp only [Nat.size_eq_bits_len]
  change _ ↔ rawBit i (2^((x 0).size*(x 1).size):Nat).bits
  rw [ATG.BinaryPVNamedPowerExact.power_bits]
  have h : ∀ n, rawBit i (List.replicate n false++[true]) ↔ i=n := by
    intro n
    unfold rawBit
    by_cases hi:i < n
    · rw [List.getElem?_append_left (by simpa using hi)]
      simp [List.getElem?_replicate,hi,show i≠n by omega]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi)]
      simp only [List.length_replicate]
      cases he:i-n with
      | zero=>simp;omega
      | succ j=>simp;omega
  rw [h]
  omega

#print axioms carryForm_exact
#print axioms xor3_exact
#print axioms add_rep
#print axioms zero_rep
#print axioms smash_rep
end
end ATG.PaperII.BinaryCNPrimitives1071
