import PaperIVSeries1079Witness

/-! Literal cyclic stationary representation and actual binary matrix
power certificates. Each matrix row below is a fully indexed dense
q-by-q matrix, not an assertion that a succinct representation is
automatically allowed in a bounded arithmetic model. -/
namespace ATG.PaperIVSeries1079
open ATG.PaperIVSeries1078
open ATG.PaperIVSeries1077

noncomputable def shiftMatrix (q k : Nat) : Matrix (Fin q) (Fin q) F₂ :=
  Matrix.of fun i j => if (i.val+k)%q = j.val then 1 else 0

theorem shift_zero (q : Nat) (hq : 0<q) : shiftMatrix q 0=1 := by
  ext i j
  change (if (i.val+0)%q=j.val then (1:F₂) else 0) = _
  rw [Nat.add_zero,Nat.mod_eq_of_lt i.isLt,Matrix.one_apply]
  by_cases hij : i=j
  · subst j; simp
  · have hv : i.val≠j.val := fun h=>hij (Fin.ext h)
    simp [hij,hv]

theorem shift_one (q : Nat) : shiftMatrix q 1=cycleTransition q := rfl

theorem shift_reduce (q k : Nat) : shiftMatrix q (k%q)=shiftMatrix q k := by
  ext i j
  change (if (i.val+k%q)%q=j.val then (1:F₂) else 0) =
    (if (i.val+k)%q=j.val then (1:F₂) else 0)
  rw [Nat.add_mod_mod]

/-- Actual dense matrix multiplication of two cyclic shifts; the single
nonzero source-column term is selected from the actual finite sum. -/
theorem shift_mul (q a b : Nat) (hq : 0<q) :
    shiftMatrix q a * shiftMatrix q b = shiftMatrix q (a+b) := by
  ext i j
  let t : Fin q := ⟨(i.val+a)%q,Nat.mod_lt _ hq⟩
  rw [Matrix.mul_apply,Finset.sum_eq_single t]
  · change ((if (i.val+a)%q=t.val then (1:F₂) else 0) *
      (if (t.val+b)%q=j.val then 1 else 0)) =
      (if (i.val+(a+b))%q=j.val then 1 else 0)
    simp only [t,if_pos,one_mul]
    rw [Nat.mod_add_mod,Nat.add_assoc]
  · intro s hs hne
    have hv : (i.val+a)%q≠s.val := fun h=>hne (Fin.ext h.symm)
    change (if (i.val+a)%q=s.val then (1:F₂) else 0) * _=0
    simp [hv]
  · simp

structure ShiftRow where
  exponent : Nat
  child : Nat
  square : Nat
  value : Nat
deriving Repr

structure ShiftResult where
  value : Nat
  rows : List ShiftRow
deriving Repr

/-- Actual executable compressed-index residue recursion. We expand its
recorded residues to dense matrices and independently check each actual
matrix multiplication below. -/
def shiftRecord (q n : Nat) : ShiftResult :=
  if n=0 then ⟨0,[⟨0,0,0,0⟩]⟩
  else
    let r := shiftRecord q (n/2)
    let y := (r.value+r.value)%q
    let z := if n%2=0 then y else (y+1)%q
    ⟨z,⟨n,r.value,y,z⟩::r.rows⟩
termination_by n
decreasing_by omega

theorem shiftRecord_value (q n : Nat) :
    (shiftRecord q n).value = n%q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [shiftRecord.eq_1 q n]
    by_cases h0 : n=0
    · simp [h0]
    · simp only [h0,if_false,ih (n/2) (by omega)]
      by_cases hm : n%2=0
      · simp only [hm,if_true]
        rw [Nat.mod_add_mod,Nat.add_mod_mod]
        congr 1; omega
      · simp only [hm,if_false]
        have hadd : (n/2%q+n/2%q)%q = (n/2+n/2)%q := by
          rw [Nat.mod_add_mod,Nat.add_mod_mod]
        rw [hadd,Nat.mod_add_mod]
        congr 1; omega

theorem shiftRecord_length (q n : Nat) :
    (shiftRecord q n).rows.length≤Nat.size n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [shiftRecord.eq_1 q n]
    by_cases h0 : n=0
    · subst n; simp
    · simp only [h0,if_false,List.length_cons]
      have hlen := ih (n/2) (by omega)
      have hsize := size_halve_lt n (by omega)
      omega

structure MatrixRow (q : Nat) where
  exponent : Nat
  child : Matrix (Fin q) (Fin q) F₂
  square : Matrix (Fin q) (Fin q) F₂
  value : Matrix (Fin q) (Fin q) F₂

noncomputable def expandRow (q : Nat) (r : ShiftRow) : MatrixRow q :=
  ⟨r.exponent,shiftMatrix q r.child,shiftMatrix q r.square,shiftMatrix q r.value⟩

noncomputable def matrixWitness (q n : Nat) : List (MatrixRow q) :=
  (shiftRecord q n).rows.map (expandRow q)

/-- Actual supplied full matrix multiplication checks. The previous
result appears in the next record as the child matrix. A passing
certificate cannot substitute only a residue or a claimed rank. -/
def ValidMatrixPow (q : Nat) (M : Matrix (Fin q) (Fin q) F₂)
    (e : Nat) (v : Matrix (Fin q) (Fin q) F₂) : List (MatrixRow q) → Prop
  | [] => False
  | r::rs =>
    r.exponent=e ∧ r.value=v ∧
    if e=0 then rs=[] ∧ v=1
    else r.square=r.child*r.child ∧
      v=(if e%2=0 then r.square else r.square*M) ∧
      ValidMatrixPow q M (e/2) r.child rs

theorem matrixWitness_valid (q n : Nat) (hq : 0<q) :
    ValidMatrixPow q (cycleTransition q) n
      (shiftMatrix q (shiftRecord q n).value) (matrixWitness q n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold matrixWitness
    rw [shiftRecord.eq_1 q n]
    by_cases h0 : n=0
    · subst n
      simp [ValidMatrixPow,expandRow,shift_zero q hq]
    · simp only [h0,if_false,List.map_cons,ValidMatrixPow,expandRow,true_and]
      have hs : shiftMatrix q (((shiftRecord q (n/2)).value +
          (shiftRecord q (n/2)).value)%q) =
          shiftMatrix q (shiftRecord q (n/2)).value *
            shiftMatrix q (shiftRecord q (n/2)).value := by
        rw [shift_reduce,shift_mul _ _ _ hq]
      refine ⟨hs,?_,ih (n/2) (by omega)⟩
      by_cases hm : n%2=0
      · simp [hm]
      · simp only [hm,if_false]
        rw [shift_reduce,←shift_one q,shift_mul _ _ _ hq]

/-- Arbitrary valid matrix-power witness yields the actual matrix
power, for every finite q and every input exponent (not just the
special cycle or the generated certificate). -/
theorem validMatrixPow_sound (q : Nat) (M : Matrix (Fin q) (Fin q) F₂)
    (e : Nat) (v : Matrix (Fin q) (Fin q) F₂) (rows : List (MatrixRow q))
    (h : ValidMatrixPow q M e v rows) : v=M^e := by
  induction rows generalizing e v with
  | nil => exact False.elim h
  | cons r rs ih =>
    obtain ⟨he,hv,hc⟩ := h
    by_cases h0 : e=0
    · rw [h0] at hc ⊢
      simp only [if_true,pow_zero] at hc ⊢
      exact hc.2
    · simp only [h0,if_false] at hc
      obtain ⟨hs,hval,hchild⟩ := hc
      have heq := ih (e/2) r.child hchild
      rw [hval,hs,heq]
      by_cases hm : e%2=0
      · simp only [hm,if_true,←pow_add]
        congr 1; omega
      · simp only [hm,if_false,←pow_add,←pow_succ]
        congr 1; omega

theorem matrixWitness_length (q n : Nat) :
    (matrixWitness q n).length≤Nat.size n+1 := by
  unfold matrixWitness
  simpa using shiftRecord_length q n

/-- Flatten the individually indexed entries into a literal rectangular
row table; this charges every q² element. -/
noncomputable def literalDense {a b : Nat} (M : Matrix (Fin a) (Fin b) F₂) :
    List (List F₂) :=
  List.ofFn fun i=>List.ofFn fun j=>M i j

theorem literalDense_dims {a b : Nat} (M : Matrix (Fin a) (Fin b) F₂) :
    (literalDense M).length=a ∧ ∀ r∈literalDense M,r.length=b := by
  unfold literalDense
  refine ⟨List.length_ofFn,?_⟩
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact List.length_ofFn

theorem literalDense_entry {a b : Nat} (M : Matrix (Fin a) (Fin b) F₂)
    (i : Fin a) (j : Fin b) :
    (((literalDense M).get ⟨i.val,by rw [(literalDense_dims M).1];exact i.isLt⟩).get
      ⟨j.val,by simp [literalDense]⟩) = M i j := by
  simp [literalDense]

/-- Genuine dense data for the stationary code; all rows of matrices
and both boundary vectors fully materialized. -/
structure LiteralCode where
  left : List (List F₂)
  bulk : List (List F₂)
  right : List (List F₂)

noncomputable def literalCycle (p q : Nat) : LiteralCode :=
  ⟨literalDense (cycleRow q 0),literalDense (cycleTransition q),
    literalDense (cycleLabels q (fun i => (ratWord p q i.val:F₂)))⟩

theorem literalCycle_dimensions (p q : Nat) :
    (literalCycle p q).left.length=1 ∧
    (∀ r∈(literalCycle p q).left,r.length=q) ∧
    (literalCycle p q).bulk.length=q ∧
    (∀ r∈(literalCycle p q).bulk,r.length=q) ∧
    (literalCycle p q).right.length=q ∧
    (∀ r∈(literalCycle p q).right,r.length=1) := by
  exact ⟨(literalDense_dims _).1,(literalDense_dims _).2,
    (literalDense_dims _).1,(literalDense_dims _).2,
    (literalDense_dims _).1,(literalDense_dims _).2⟩

end ATG.PaperIVSeries1079
