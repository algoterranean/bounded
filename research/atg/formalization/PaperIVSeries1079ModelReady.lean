import PaperIVSeries1079Matrix

/-! Joint actual reference and stationary model certificates for every
binary index in the ultra horizon. The standard lower and the finite
horizon side now refer to the same executable reference checker.
This is model-ready data, not a completed old-language formula
interpretation or bounded-arithmetic independence theorem. -/
namespace ATG.PaperIVSeries1079
open ATG.PaperIVSeries1078
open ATG.PaperIVSeries1077

def ValidStationary (p q n : Nat) (v : F₂)
    (A : Matrix (Fin q) (Fin q) F₂) (rows : List (MatrixRow q)) : Prop :=
  ValidMatrixPow q (cycleTransition q) n A rows ∧
    ((cycleRow q 0 * A)*cycleLabels q (fun i => (ratWord p q i.val:F₂))) 0 0 = v

theorem stationary_witness_valid (p q n : Nat) (hq : 0<q) :
    ValidStationary p q n (ratWord p q n:F₂)
      (shiftMatrix q (shiftRecord q n).value) (matrixWitness q n) := by
  have hpow := matrixWitness_valid q n hq
  refine ⟨hpow,?_⟩
  rw [validMatrixPow_sound _ _ _ _ _ hpow]
  have he := rational_cycle_exact p q n hq
  exact he

theorem stationary_witness_sound (p q n : Nat) (hq : 0<q) (v : F₂)
    (A : Matrix (Fin q) (Fin q) F₂) (rows : List (MatrixRow q))
    (h : ValidStationary p q n v A rows) :
    v=(ratWord p q n:F₂) := by
  obtain ⟨hp,hv⟩ := h
  rw [validMatrixPow_sound _ _ _ _ _ hp] at hv
  exact hv.symm.trans (rational_cycle_exact p q n hq)

def denseSlots (s : List (List F₂)) : Nat :=
  (s.map List.length).sum

theorem constant_row_slots (s : List (List F₂)) (b : Nat)
    (h : ∀ r∈s,r.length=b) : denseSlots s=s.length*b := by
  unfold denseSlots
  induction s with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [h r (List.mem_cons_self ..),ih (fun x hx=>h x (List.mem_cons_of_mem _ hx)),add_comm]

theorem literalDense_slots {a b : Nat} (M : Matrix (Fin a) (Fin b) F₂) :
    denseSlots (literalDense M)=a*b := by
  obtain ⟨hl,hr⟩ := literalDense_dims M
  rw [constant_row_slots _ b hr,hl]

def literalCodeSlots (c : LiteralCode) : Nat :=
  denseSlots c.left + denseSlots c.bulk + denseSlots c.right

theorem literalCycle_slots (p q : Nat) :
    literalCodeSlots (literalCycle p q)=q^2+2*q := by
  unfold literalCodeSlots literalCycle
  rw [literalDense_slots,literalDense_slots,literalDense_slots]
  ring

/-- Every matrix record charges all three genuine q-by-q field arrays. -/
noncomputable def matrixRowSlots {q : Nat} (r : MatrixRow q) : Nat :=
  denseSlots (literalDense r.child)+denseSlots (literalDense r.square)+denseSlots (literalDense r.value)

theorem matrixRow_slots {q : Nat} (r : MatrixRow q) :
    matrixRowSlots r=3*q^2 := by
  unfold matrixRowSlots
  rw [literalDense_slots,literalDense_slots,literalDense_slots]
  ring

theorem matrixWitness_slots (q n : Nat) :
    ((matrixWitness q n).map matrixRowSlots).sum≤(Nat.size n+1)*(3*q^2) := by
  have h := sum_map_bound (matrixWitness q n) matrixRowSlots (3*q^2)
    (fun r hr=>le_of_eq (matrixRow_slots r))
  exact le_trans h (Nat.mul_le_mul_right _ (matrixWitness_length q n))

/-- Standard truth for the exact executable target (not a real oracle):
no finite-dimensional stationary unary GF2 representation agrees with it
on all numerical indices. -/
theorem executable_standard_no_rep {d : Nat}
    (u : Matrix (Fin 1) (Fin d) F₂) (M : Matrix (Fin d) (Fin d) F₂)
    (v : Matrix (Fin d) (Fin 1) F₂) :
    ¬ ∀ n, stationary u M v n=(checkerBit n:F₂) := by
  intro h
  apply ultra_no_stationary u M v
  intro n
  rw [← (checker_correct n).2,h]

/-- Joint certificate family for the finite opposite-model horizon.
Both actual complete witnesses exist; they are functional and agree
on every retained-size binary index in the displayed horizon.
The literal matrix-array entry count includes all dense entries. -/
theorem binary_model_ready (j c n : Nat) (hj : c≤j)
    (hn : n≤2^(ultraDen j^c)) :
    TraceLog n 1 10 (checkerBit n) (checkerWitness n) ∧
      ValidStationary (ultraNum j) (ultraDen j) n (checkerBit n:F₂)
        (shiftMatrix (ultraDen j) (shiftRecord (ultraDen j) n).value)
        (matrixWitness (ultraDen j) n) ∧
      ((checkerWitness n).map stagePowerCount).sum≤
        (Nat.size (n+1)+2)*(6*Nat.size (n+1)+14) ∧
      ((matrixWitness (ultraDen j) n).map matrixRowSlots).sum≤
        (Nat.size n+1)*(3*ultraDen j^2) ∧
      literalCodeSlots (literalCycle (ultraNum j) (ultraDen j))=
        ultraDen j^2+2*ultraDen j := by
  refine ⟨checker_witness_valid n, ?_,checker_total_power_rows n,
    matrixWitness_slots _ _,literalCycle_slots _ _⟩
  rw [checker_binary_horizon j c hj n hn]
  exact stationary_witness_valid _ _ _ (ultra_den_pos j)

/-- Any two supplied checker and stationary witnesses at the same actual
index in the binary horizon agree, not merely the chosen witnesses. -/
theorem binary_model_all_witnesses (j c n : Nat) (hj : c≤j)
    (hn : n≤2^(ultraDen j^c))
    (b : Nat) (w : List StageWitness) (v : F₂)
    (A : Matrix (Fin (ultraDen j)) (Fin (ultraDen j)) F₂)
    (m : List (MatrixRow (ultraDen j)))
    (hw : TraceLog n 1 10 b w)
    (hm : ValidStationary (ultraNum j) (ultraDen j) n v A m) :
    (b:F₂)=v := by
  rw [checker_witness_sound _ _ _ hw,checker_binary_horizon j c hj n hn]
  exact (stationary_witness_sound _ _ _ (ultra_den_pos j) _ _ _ hm).symm

/-- With any fixed polynomial dense encoding overhead budget L+2≤q^d,
all binary indices of length ≤(L+2)^C have the exact two actual
locally checked records, including the whole dense stationary power
trace. This is the ordinary finite precursor for the canonical cut. -/
theorem binary_dense_model_ready (j d C L n : Nat) (hj : d*C≤j)
    (hsize : L+2≤ultraDen j^d) (hn : Nat.size n≤(L+2)^C) :
    TraceLog n 1 10 (checkerBit n) (checkerWitness n) ∧
      ValidStationary (ultraNum j) (ultraDen j) n (checkerBit n:F₂)
        (shiftMatrix (ultraDen j) (shiftRecord (ultraDen j) n).value)
        (matrixWitness (ultraDen j) n) := by
  have hp : (L+2)^C≤ultraDen j^(d*C) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hsize C
  have hnum : n≤2^(ultraDen j^(d*C)) :=
    le_trans (Nat.le_of_lt (Nat.size_le.mp hn)) (Nat.pow_le_pow_right (by decide) hp)
  have h := binary_model_ready j (d*C) n hj hnum
  exact ⟨h.1,h.2.1⟩

end ATG.PaperIVSeries1079
