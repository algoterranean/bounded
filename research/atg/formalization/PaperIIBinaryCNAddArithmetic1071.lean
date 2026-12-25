import BinaryPVGrammarBits
namespace ATG.PaperII.BinaryCNAddArithmetic1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits ATG.NonstandardStrings
noncomputable section
def carry (a b i:Nat) : Prop :=
  ∃ j < i, rawBit j a.bits ∧ rawBit j b.bits ∧
    ∀ k, j < k → k < i → rawBit k a.bits ∨ rawBit k b.bits
theorem carry_zero (a b:Nat) : ¬carry a b 0 := by simp [carry]
theorem carry_succ (a b i:Nat) : carry a b (i+1) ↔
    (rawBit i a.bits ∧ rawBit i b.bits) ∨
      (carry a b i ∧ (rawBit i a.bits ∨ rawBit i b.bits)) := by
  constructor
  · rintro ⟨j,hj,ha,hb,h⟩
    by_cases hji:j=i
    · subst j; exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨⟨j,by omega,ha,hb,fun k hk hki=>h k hk (by omega)⟩,h i (by omega) (by omega)⟩
  · rintro (⟨ha,hb⟩|⟨⟨j,hj,ha,hb,h⟩,hi⟩)
    · exact ⟨i,by omega,ha,hb,fun k hk hki=>False.elim (by omega)⟩
    · refine ⟨j,by omega,ha,hb,fun k hk hki=>?_⟩
      by_cases he:k=i
      · simpa [he] using hi
      · exact h k hk (by omega)
def cv (a b i:Nat) : Nat := by
  classical
  exact if carry a b i then 1 else 0
theorem cv_succ (a b i:Nat) : cv a b (i+1)=(msp a i%2+msp b i%2+cv a b i)/2 := by
  unfold cv
  rw [show carry a b (i+1) ↔ _ from carry_succ a b i]
  rw [rawBit_numeric,rawBit_numeric]
  by_cases ha:msp a i%2=1 <;> by_cases hb:msp b i%2=1 <;> by_cases hc:carry a b i <;> simp [ha,hb,hc] <;> omega
theorem msp_succ (a i:Nat) : msp a (i+1)=msp a i/2 := by
  unfold msp
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
theorem sum_shift (a b i:Nat) : msp (a+b) i=msp a i+msp b i+cv a b i := by
  induction i with
  | zero=>simp [msp,cv,carry_zero]
  | succ i ih=>
    rw [msp_succ,ih,msp_succ,msp_succ,cv_succ]
    omega
theorem sum_bit (a b i:Nat) : rawBit i (a+b).bits ↔
    (rawBit i a.bits ∧ ¬rawBit i b.bits ∧ ¬carry a b i) ∨
    (¬rawBit i a.bits ∧ rawBit i b.bits ∧ ¬carry a b i) ∨
    (¬rawBit i a.bits ∧ ¬rawBit i b.bits ∧ carry a b i) ∨
    (rawBit i a.bits ∧ rawBit i b.bits ∧ carry a b i) := by
  rw [rawBit_numeric,sum_shift,rawBit_numeric,rawBit_numeric]
  unfold cv
  by_cases ha:msp a i%2=1 <;> by_cases hb:msp b i%2=1 <;> by_cases hc:carry a b i <;> simp [ha,hb,hc] <;> omega
#print axioms carry_succ
#print axioms cv_succ
#print axioms sum_shift
#print axioms sum_bit
end
end ATG.PaperII.BinaryCNAddArithmetic1071
