import PaperIVLocal1078Three

/-! The PI987 tame family is a finite literal critical system of local
rows, with an actual supplied SDR (identity on labeled row slots). -/
namespace ATG.PaperIVLocal1078
open ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)

abbrev Factor (n : Nat) := Fin (n+1) × Bool

def rowSupport (n : Nat) (r : Factor n) : Finset (Factor n) :=
  if r.2 then {(r.1,false),(r.1,true)}
  else if h : r.1.val<n then
    {(r.1,false),(r.1,true),(⟨r.1.val+1,by omega⟩,false)}
  else {(r.1,false),(r.1,true)}

theorem support_owner (n : Nat) (r : Factor n) : r∈rowSupport n r := by
  rcases r with ⟨i,b⟩
  cases b <;> simp [rowSupport]
  split <;> simp

theorem support_le_three (n : Nat) (r : Factor n) :
    (rowSupport n r).card≤3 := by
  unfold rowSupport
  split
  · have h := Finset.card_insert_le (r.1,false) ({(r.1,true)} : Finset (Factor n))
    simp only [Finset.card_singleton] at h
    exact h.trans (by decide)
  · split
    next ht =>
      let z : Factor n := (⟨r.1.val+1,by omega⟩,false)
      have h1 := Finset.card_insert_le (r.1,false) ({(r.1,true),z} : Finset (Factor n))
      have h2 := Finset.card_insert_le (r.1,true) ({z} : Finset (Factor n))
      have h3 : ({(r.1,false),(r.1,true),z} : Finset (Factor n)).card≤3 := by
        simp only [Finset.card_singleton] at h2
        omega
      exact h3
    next =>
      have h := Finset.card_insert_le (r.1,false) ({(r.1,true)} : Finset (Factor n))
      simp only [Finset.card_singleton] at h
      exact h.trans (by decide)

/-- Every nonterminal recurrence row genuinely has three distinct labels. -/
theorem recurrence_support_three (n : Nat) (i : Fin (n+1)) (hi : i.val<n) :
    (rowSupport n (i,false)).card=3 := by
  let j : Fin (n+1) := ⟨i.val+1,by omega⟩
  have hij : i≠j := by
    intro h
    have hh := congrArg Fin.val h
    dsimp [j] at hh
    omega
  have hj : (i,false) ∉ ({(i,true),(j,false)} : Finset (Factor n)) := by
    simp [hij]
  have hh : (i,true) ∉ ({(j,false)} : Finset (Factor n)) := by simp
  simp only [rowSupport,Bool.false_eq_true,if_false,hi,dif_pos]
  change ({(i,false),(i,true),(j,false)} : Finset (Factor n)).card=3
  rw [Finset.card_insert_of_notMem hj,Finset.card_insert_of_notMem hh,Finset.card_singleton]

theorem support_critical (n : Nat) :
    Fintype.card (Factor n)=2*(n+1) ∧
    ∃ owner : Factor n→Factor n, Function.Injective owner ∧
      (∀ r, owner r∈rowSupport n r) ∧ (∀ r, (rowSupport n r).card≤3) := by
  refine ⟨by simp [Factor,Nat.mul_comm],id,Function.injective_id,support_owner n,support_le_three n⟩

variable {K : Type*} [Field K]

def rowValue (n : Nat) (a : K) (p : Factor n→Line K) (r : Factor n) : Prop :=
  if r.2 then copyRow (p (r.1,false)) (p (r.1,true))
  else if h : r.1.val<n then
    threeRow (p (r.1,false)) (p (r.1,true)) (p (⟨r.1.val+1,by omega⟩,false))
  else lastRow (p (r.1,false)) (p (r.1,true)) a

/-- Actual row evaluation depends only on its literal support. -/
theorem rowValue_local (n : Nat) (a : K) (r : Factor n)
    (p q : Factor n→Line K)
    (h : ∀ v∈rowSupport n r, p v=q v) :
    rowValue n a p r ↔ rowValue n a q r := by
  rcases r with ⟨i,b⟩
  cases b
  · by_cases hi : i.val<n
    · have h0 := h (i,false) (by simp [rowSupport,hi])
      have h1 := h (i,true) (by simp [rowSupport,hi])
      have h2 := h (⟨i.val+1,by omega⟩,false) (by simp [rowSupport,hi])
      simp only [rowValue,Bool.false_eq_true,if_false,hi,dif_pos,h0,h1,h2]
    · have h0 := h (i,false) (by simp [rowSupport,hi])
      have h1 := h (i,true) (by simp [rowSupport,hi])
      simp [rowValue,hi,h0,h1]
  · have h0 := h (i,false) (by simp [rowSupport])
    have h1 := h (i,true) (by simp [rowSupport])
    simp only [rowValue,if_true,h0,h1]

/-- Finite rows and factors have exactly 2(n+1) slots. The point theorem
for these finite local rows is identical to the homogeneous tower relation,
not an encoded point with a hidden auxiliary assignment. -/
theorem finite_family_iff (n : Nat) (a : K) :
    (∃ p : Factor n→Line K, ∀ r, rowValue n a p r) ↔ ThreePoint K n a := by
  constructor
  · rintro ⟨p,hp⟩
    let x : Nat→Line K := fun i => if h : i≤n then p (⟨i,by omega⟩,false) else defaultLine
    let y : Nat→Line K := fun i => if h : i≤n then p (⟨i,by omega⟩,true) else defaultLine
    refine ⟨x,y,?_ ,?_,?_⟩
    · intro i hi
      have h := hp (⟨i,by omega⟩,true)
      simpa [rowValue,x,y,hi] using h
    · intro i hi
      have h := hp (⟨i,by omega⟩,false)
      have h1 : i≤n := by omega
      have h2 : i+1≤n := by omega
      simpa [rowValue,x,y,hi,h1,h2] using h
    · have h := hp (⟨n,by omega⟩,false)
      simpa [rowValue,x,y] using h
  · rintro ⟨x,y,hcopy,hstep,hlast⟩
    let p : Factor n→Line K := fun r => if r.2 then y r.1.val else x r.1.val
    refine ⟨p,?_⟩
    intro r
    rcases r with ⟨i,b⟩
    have hi : i.val≤n := by omega
    cases b
    · by_cases hlt : i.val<n
      · simpa [rowValue,p,hlt] using hstep _ hlt
      · have he : i.val=n := by omega
        simpa [rowValue,p,hlt,he] using hlast
    · simpa [rowValue,p] using hcopy _ hi

open ATG.FivePowerPath
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem finite_family_degree [CharP K 5] [Fintype K] (n d : Nat)
    (hc : Fintype.card K=5^d) (h : ∃ p : Factor n→Line K, ∀ r, rowValue n 2 p r) :
    2^(n+1) ∣ d :=
  three_degree_divisibility n d hc ((finite_family_iff n 2).mp h)

theorem finite_family_witness (n : Nat) :
    ∃ p : Factor n→Line (WitnessField n), ∀ r, rowValue n 2 p r :=
  (finite_family_iff n 2).mpr (three_witness n)

#print axioms support_owner
#print axioms support_le_three
#print axioms recurrence_support_three
#print axioms support_critical
#print axioms rowValue_local
#print axioms finite_family_iff
#print axioms finite_family_degree
#print axioms finite_family_witness
end ATG.PaperIVLocal1078
