import PrefixPad2689

/-! One actual LPV vertex transposition. Cardinalities are preserved by
explicit bounded single-flag insertion (not an assumed bijection axiom). -/
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
namespace R2697
open Link Simulation
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

open scoped Classical
noncomputable def swap (a b i : M.Num) :=
  if i = a then b else if i = b then a else i

def swapTerm (a b i : LFPNumTerm Γ) : LFPNumTerm Γ :=
  .len (Branch.cond (.eqNum i a) (Partial.ones b)
    (Branch.cond (.eqNum i b) (Partial.ones a) (Partial.ones i)))

theorem swapTerm_spec (a b i : LFPNumTerm Γ) (ρ : Context M Γ) :
    (swapTerm a b i).eval M.toLFPInterp ρ =
      swap M (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) (i.eval M.toLFPInterp ρ) := by
  let E := M.toLFPInterp
  unfold swapTerm swap
  change M.len ((Branch.cond (.eqNum i a) (Partial.ones b)
    (Branch.cond (.eqNum i b) (Partial.ones a) (Partial.ones i))).eval E ρ) = _
  by_cases ha : i.eval E ρ = a.eval E ρ
  · rw [if_pos ha,Branch.cond_yes M (.eqNum i a) ρ _ _ ha,Partial.length_ones]
  rw [if_neg ha,Branch.cond_no M (.eqNum i a) ρ _ _ ha]
  by_cases hb : i.eval E ρ = b.eval E ρ
  · rw [if_pos hb,Branch.cond_yes M (.eqNum i b) ρ _ _ hb,Partial.length_ones]
  rw [if_neg hb,Branch.cond_no M (.eqNum i b) ρ _ _ hb,Partial.length_ones]

theorem swap_twice (a b i : M.Num) : swap M a b (swap M a b i) = i := by
  by_cases ha : i=a
  · subst i
    by_cases hab : b=a <;> simp [swap,hab]
  by_cases hb : i=b
  · subst i
    simp [swap,ha]
  simp [swap,ha,hb]

theorem swap_inj (a b : M.Num) {i j : M.Num} (h : swap M a b i = swap M a b j) : i=j := by
  have he := congrArg (swap M a b) h
  rwa [swap_twice,swap_twice] at he

theorem swap_lt {n a b i : M.Num} (ha : M.lt a n) (hb : M.lt b n) (hi : M.lt i n) :
    M.lt (swap M a b i) n := by
  by_cases h1 : i=a
  · simp [swap,h1,hb]
  by_cases h2 : i=b
  · rw [swap,if_neg h1,if_pos h2]
    exact ha
  simp [swap,h1,h2,hi]

abbrev SArgs : List Sort2 := [.num,.num,.str]
def swapSetSpec : OpenFormula (.num :: SArgs) :=
  let i := LFPNumTerm.var (Γ := .num :: SArgs) .here
  let a := LFPNumTerm.var (Γ := .num :: SArgs) (.there .here)
  let b := LFPNumTerm.var (Γ := .num :: SArgs) (.there (.there .here))
  let S := LFPStrTerm.svar (Γ := .num :: SArgs) (.there (.there (.there .here)))
  .bit S (swapTerm a b i)

def baseSpec : OpenFormula (.num :: SArgs) :=
  let i := LFPNumTerm.var (Γ := .num :: SArgs) .here
  let a := LFPNumTerm.var (Γ := .num :: SArgs) (.there .here)
  let b := LFPNumTerm.var (Γ := .num :: SArgs) (.there (.there .here))
  let S := LFPStrTerm.svar (Γ := .num :: SArgs) (.there (.there (.there .here)))
  .and (.bit S i) (.and (.not (.eqNum i a)) (.not (.eqNum i b)))

def setData (a b : M.Num) (S : M.Str) : Context M SArgs :=
  ScopedEnv.cons a (ScopedEnv.cons b (Count.on M S))

def swapSet (n a b : M.Num) (S : M.Str) :=
  Mark.flags M swapSetSpec (setData M a b S) n

def clearPair (n a b : M.Num) (S : M.Str) :=
  Mark.flags M baseSpec (setData M a b S) n

def swapSetTerm (n a b : LFPNumTerm Γ) (S : LFPStrTerm Γ) : LFPStrTerm Γ :=
  .compStr (.var .here) (skip.propT swapSetSpec)
    (.consNum n (.consNum a (.consNum b (.consStr S .nil))))

theorem swapSetTerm_spec (n a b : LFPNumTerm Γ) (S : LFPStrTerm Γ) (ρ : Context M Γ) :
    (swapSetTerm n a b S).eval M.toLFPInterp ρ =
      swapSet M (n.eval M.toLFPInterp ρ) (a.eval M.toLFPInterp ρ) (b.eval M.toLFPInterp ρ) (S.eval M.toLFPInterp ρ) := rfl

theorem set_bit (n a b : M.Num) (S : M.Str) (i : M.Num) :
    M.bit (swapSet M n a b S) i ↔ M.lt i n ∧ M.bit S (swap M a b i) := by
  rw [swapSet,Mark.bit]
  simp only [swapSetSpec,OpenFormula.Realize,swapTerm_spec,LFPNumTerm.eval]
  rfl

theorem clear_bit (n a b : M.Num) (S : M.Str) (i : M.Num) :
    M.bit (clearPair M n a b S) i ↔ M.lt i n ∧ M.bit S i ∧ i ≠ a ∧ i ≠ b := by
  rw [clearPair,Mark.bit]
  rfl

theorem swap_set_len (n a b : M.Num) (S : M.Str) : M.le (M.len (swapSet M n a b S)) n := by
  apply leFromBits M
  intro i hi
  exact ((set_bit M n a b S i).mp hi).1

theorem swap_count (n a b : M.Num) (S : M.Str) (ha : M.lt a n) (hb : M.lt b n) :
    Count.total M (swapSet M n a b S) n = Count.total M S n := by
  by_cases hab : a=b
  · subst b
    apply Count.congr M
    intro j hj
    by_cases h : j=a <;> simp [set_bit,hj,ha,swap,h]
  by_cases hA : M.bit S a <;> by_cases hB : M.bit S b
  · apply Count.congr M
    intro j hj
    by_cases h : j=a
    · subst j; simp [set_bit,ha,swap,hA,hB]
    by_cases h' : j=b
    · subst j; simp [set_bit,hb,swap,hab,h,hA,hB]
    simp [set_bit,hj,swap,h,h']
  · let C := clearPair M n a b S
    have h1 : Count.total M S n = M.add (Count.total M C n) M.one := by
      apply Count.plusOne M ha
      · intro j hj
        change M.bit S j ↔ M.bit (clearPair M n a b S) j ∨ j=a
        by_cases h : j=a
        · subst j; simp [clear_bit,ha,hA]
        by_cases h' : j=b
        · subst j; simp [clear_bit,hb,hB,h]
        simp [clear_bit,hj,h,h']
      · change ¬M.bit (clearPair M n a b S) a
        simp [clear_bit]
    have h2 : Count.total M (swapSet M n a b S) n = M.add (Count.total M C n) M.one := by
      apply Count.plusOne M hb
      · intro j hj
        change M.bit (swapSet M n a b S) j ↔ M.bit (clearPair M n a b S) j ∨ j=b
        by_cases h : j=a
        · subst j; simp [set_bit,clear_bit,ha,swap,hB,hab]
        by_cases h' : j=b
        · subst j; simp [set_bit,clear_bit,hb,swap,hA,h]
        simp [set_bit,clear_bit,hj,swap,h,h']
      · change ¬M.bit (clearPair M n a b S) b
        simp [clear_bit]
    exact h2.trans h1.symm
  · let C := clearPair M n a b S
    have h1 : Count.total M S n = M.add (Count.total M C n) M.one := by
      apply Count.plusOne M hb
      · intro j hj
        change M.bit S j ↔ M.bit (clearPair M n a b S) j ∨ j=b
        by_cases h : j=a
        · subst j; simp [clear_bit,ha,hA,hab]
        by_cases h' : j=b
        · subst j; simp [clear_bit,hb,hB,h]
        simp [clear_bit,hj,h,h']
      · change ¬M.bit (clearPair M n a b S) b
        simp [clear_bit]
    have h2 : Count.total M (swapSet M n a b S) n = M.add (Count.total M C n) M.one := by
      apply Count.plusOne M ha
      · intro j hj
        change M.bit (swapSet M n a b S) j ↔ M.bit (clearPair M n a b S) j ∨ j=a
        by_cases h : j=a
        · subst j; simp [set_bit,clear_bit,ha,swap,hB]
        by_cases h' : j=b
        · subst j; simp [set_bit,clear_bit,hb,swap,hA,h]
        simp [set_bit,clear_bit,hj,swap,h,h']
      · change ¬M.bit (clearPair M n a b S) a
        simp [clear_bit]
    exact h2.trans h1.symm
  · apply Count.congr M
    intro j hj
    by_cases h : j=a
    · subst j; simp [set_bit,ha,swap,hA,hB]
    by_cases h' : j=b
    · subst j; simp [set_bit,hb,swap,h,hA,hB]
    simp [set_bit,hj,swap,h,h']

#print axioms swapTerm_spec
#print axioms swap_twice
#print axioms swap_inj
#print axioms swap_lt
#print axioms swapSetTerm_spec
#print axioms set_bit
#print axioms clear_bit
#print axioms swap_set_len
#print axioms swap_count
end R2697
