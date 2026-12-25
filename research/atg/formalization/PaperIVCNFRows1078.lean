import PaperIVWeightRows1078
namespace ATG.PaperIVCoordinate1077
open scoped BigOperators
/-! Explicit 3-CNF positional subset-sum construction. An item is indexed
even when it has the same encoded weight as another item. Each literal is
represented by its variable and the Boolean value satisfying that literal.
Clauses use exactly three positions; repeated literals are permitted. -/
abbrev CNF3 (n m : ℕ) := Fin m → Fin 3 → Fin n × Bool

def clauseTally {n m : ℕ} (F : CNF3 n m) (a : Assign n) (j : Fin m) : ℕ :=
  ∑ k : Fin 3, if a (F j k).1 = (F j k).2 then 1 else 0

theorem clauseTally_le {n m : ℕ} (F : CNF3 n m) (a : Assign n) (j : Fin m) :
    clauseTally F a j ≤ 3 := by
  unfold clauseTally
  calc
    _ ≤ ∑ _ : Fin 3, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro k _
      split <;> omega
    _ = 3 := by simp

def variableRow {n m : ℕ} (F : CNF3 n m) (i : Fin n) (s : Bool) : Fin (n+m) → ℕ :=
  Fin.addCases (fun j : Fin n => if i = j then 1 else 0)
    (fun j : Fin m => ∑ k : Fin 3, if F j k = (i,s) then 1 else 0)

def slackRow {n m : ℕ} (j : Fin m) (d : ℕ) : Fin (n+m) → ℕ :=
  Fin.addCases (fun _ : Fin n => 0) (fun z : Fin m => if z = j then d else 0)

def rows {n m : ℕ} (F : CNF3 n m) : Fin ((n+n)+(m+m)) → Fin (n+m) → ℕ :=
  Fin.addCases (Fin.addCases (fun i => variableRow F i true) (fun i => variableRow F i false))
    (Fin.addCases (fun j => slackRow j 1) (fun j => slackRow j 2))

def pickBits {n m : ℕ} (p : Picks n) (s : Picks m) : Fin ((n+n)+(m+m)) → Bool :=
  Fin.addCases (Fin.addCases (fun i => (p i).1) (fun i => (p i).2))
    (Fin.addCases (fun j => (s j).1) (fun j => (s j).2))

def targetDigits (n m : ℕ) : Fin (n+m) → ℕ :=
  Fin.addCases (fun _ : Fin n => 1) (fun _ : Fin m => 4)

theorem varColumn {n m : ℕ} (F : CNF3 n m) (p : Picks n) (s : Picks m) (j : Fin n) :
    totalColumns (rows F) (pickBits p s) (Fin.castAdd m j) =
      selectedValue (p j).1 + selectedValue (p j).2 := by
  unfold totalColumns rows pickBits
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, variableRow,slackRow, ite_self]
  simp only [selectedValue]
  have h (f : Fin n → Bool) : (∑ i : Fin n, if f i then (if i = j then (1:ℕ) else 0) else 0) =
      if f j then 1 else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  rw [h, h]
  simp

def pickedLiteral {n m : ℕ} (F : CNF3 n m) (p : Picks n) (j : Fin m) (k : Fin 3) : ℕ :=
  let l := F j k
  selectedValue (if l.2 then (p l.1).1 else (p l.1).2)

theorem regroup_literals {n m : ℕ} (F : CNF3 n m) (f : Fin n → Bool) (b : Bool) (j : Fin m) :
    (∑ i : Fin n, if f i then ∑ k : Fin 3, if F j k = (i,b) then (1:ℕ) else 0 else 0) =
    ∑ k : Fin 3, if (F j k).2 = b then selectedValue (f (F j k).1) else 0 := by
  calc
    _ = ∑ i : Fin n, ∑ k : Fin 3, if f i then (if F j k = (i,b) then (1:ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : f i = true
      · simp [h]
      · simp [Bool.eq_false_of_not_eq_true h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rcases e : F j k with ⟨v,c⟩
      rw [Finset.sum_eq_single v]
      · by_cases hc : c = b
        · simp [hc,selectedValue]
        · simp [hc]
      · intro i _ hi
        simp [Prod.mk.injEq, Ne.symm hi]
      · simp

theorem clauseColumn {n m : ℕ} (F : CNF3 n m) (p : Picks n) (s : Picks m) (j : Fin m) :
    totalColumns (rows F) (pickBits p s) (Fin.natAdd n j) =
      (∑ k : Fin 3, pickedLiteral F p j k) + slack (s j).1 (s j).2 := by
  unfold totalColumns rows pickBits
  simp only [Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, variableRow,slackRow]
  rw [regroup_literals,regroup_literals]
  have h (f : Fin m → Bool) (d : ℕ) :
      (∑ i : Fin m, if f i then (if j = i then d else 0) else 0) = if f j then d else 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · simp
  rw [h,h,←Finset.sum_add_distrib]
  simp only [slack]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  cases e : (F j k).2 <;> simp [e,pickedLiteral]

theorem pickedLiteral_le {n m : ℕ} (F : CNF3 n m) (p : Picks n) (j : Fin m) (k : Fin 3) :
    pickedLiteral F p j k ≤ 1 := by
  simp only [pickedLiteral, selectedValue]
  split <;> split <;> omega

theorem allColumns_bounded {n m : ℕ} (F : CNF3 n m) (p : Picks n) (s : Picks m)
    (i : Fin (n+m)) : totalColumns (rows F) (pickBits p s) i < 10 := by
  refine Fin.addCases (motive := fun i => totalColumns (rows F) (pickBits p s) i < 10) ?_ ?_ i
  · intro j
    rw [varColumn]
    unfold selectedValue
    split <;> split <;> omega
  · intro j
    rw [clauseColumn]
    apply clause_decimal_no_carry
    calc
     _ ≤ ∑ _ : Fin 3, (1:ℕ) := Finset.sum_le_sum (fun k _ => pickedLiteral_le F p j k)
     _ = 3 := by simp

theorem pickedLiteral_assignment {n m : ℕ} (F : CNF3 n m) (p : Picks n)
    (hp : ∀ i, exactOne (p i)) (j : Fin m) (k : Fin 3) :
    pickedLiteral F p j k = if (p (F j k).1).1 = (F j k).2 then 1 else 0 := by
  have h := exactOne_pair (hp (F j k).1)
  simp only [pickedLiteral, selectedValue]
  have hh : (p (F j k).1).2 = !(p (F j k).1).1 := congrArg Prod.snd h
  rw [hh]
  cases e : (p (F j k).1).1 <;> cases q : (F j k).2 <;> simp

theorem cnfWeight_iff_digits {n m : ℕ} (F : CNF3 n m) (p : Picks n) (s : Picks m) :
    selectedWeight (rows F) (pickBits p s) = digitCode (targetDigits n m) ↔
      (∀ i, exactOne (p i)) ∧ ∀ j,
        clauseTally F (fun i => (p i).1) j + slack (s j).1 (s j).2 = 4 := by
  rw [weight_iff_columns _ _ _ _ (allColumns_bounded F p s)]
  · constructor
    · intro h
      have hp : ∀ i, exactOne (p i) := fun i => by
        have hi := h (Fin.castAdd m i)
        simpa [varColumn,targetDigits,exactOne] using hi
      refine ⟨hp,fun j => ?_⟩
      have hj := h (Fin.natAdd n j)
      rw [clauseColumn] at hj
      simpa [targetDigits,Fin.addCases_right,clauseTally,pickedLiteral_assignment F p hp] using hj
    · rintro ⟨hp,hs⟩ i
      refine Fin.addCases (motive := fun i => totalColumns (rows F) (pickBits p s) i = targetDigits n m i) ?_ ?_ i
      · intro j
        simpa [varColumn,targetDigits,exactOne] using hp j
      · intro j
        rw [clauseColumn]
        simpa [targetDigits,Fin.addCases_right,clauseTally,pickedLiteral_assignment F p hp] using hs j
  · intro j
    exact Fin.addCases (motive := fun j => targetDigits n m j < 10) (fun i => by simp [targetDigits]) (fun i => by simp [targetDigits,Fin.addCases_right]) j

#print axioms clauseTally_le
#print axioms varColumn
#print axioms regroup_literals
#print axioms clauseColumn
#print axioms pickedLiteral_le
#print axioms allColumns_bounded
#print axioms pickedLiteral_assignment
#print axioms cnfWeight_iff_digits
end ATG.PaperIVCoordinate1077
