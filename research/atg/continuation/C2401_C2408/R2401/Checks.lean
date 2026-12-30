import Std
namespace R2401

def counts (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => counts x i + (if x i then 1 else 0)

theorem count_bound (x : Nat → Bool) (i : Nat) : counts x i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    simp [counts]
    split <;> omega

theorem count_recurrence (x : Nat → Bool) (i : Nat) :
  (x i=true → counts x (i+1)=counts x i+1) ∧
  (x i=false → counts x (i+1)=counts x i) := by
  cases h : x i <;> simp [counts,h]

def ngPair (i r : Nat) := (i+r)*(i+r+1)+2*r

theorem pair_interval (i r : Nat) :
    (i+r)*(i+r+1) ≤ ngPair i r ∧
    ngPair i r < (i+r+1)*(i+r+2) := by
  constructor
  · unfold ngPair;omega
  · unfold ngPair
    have h : (i+r+1)*(i+r+2) =
        (i+r)*(i+r+1)+2*(i+r+1) := by
      rw [show i+r+2=i+r+1+1 by omega,Nat.mul_add,Nat.mul_one]
      rw [show i+r+1=i+r+1 from rfl]
      rw [Nat.add_mul]
      omega
    rw [h];omega

theorem pair_injective (i r j s : Nat) (h : ngPair i r = ngPair j s) :
    i=j ∧ r=s := by
  have hi:=pair_interval i r
  have hj:=pair_interval j s
  have he : i+r=j+s := by
    by_cases hl : i+r<j+s
    · have h1 : i+r+1≤j+s := by omega
      have h2 : i+r+2≤j+s+1 := by omega
      have hm := Nat.mul_le_mul h1 h2
      omega
    · by_cases hg : j+s<i+r
      · have h1 : j+s+1≤i+r := by omega
        have h2 : j+s+2≤i+r+1 := by omega
        have hm := Nat.mul_le_mul h1 h2
        omega
      · omega
  unfold ngPair at h
  rw [he] at h
  omega

-- A mark at each canonical pair determines exactly one count at that row.
theorem canonical_row_unique (c : Nat → Nat) (h i r : Nat)
    (hi : i≤h) (hmark : ∃ j, j≤h ∧ ngPair i r=ngPair j (c j)) :
    r=c i := by
  obtain ⟨j,_,h⟩ := hmark
  obtain ⟨e,f⟩ := pair_injective i r j (c j) h
  subst j
  exact f

-- If finite oracle-free candidates cover the actual trace, OR of
-- verified positive terminal records decides the underlying language.
theorem verified_yes_selection {A R : Type} (Valid : A → R → Prop)
    (Yes : R → Prop) (L : A → Prop) (proposed : A → Nat → R)
    (N : Nat) (sound : ∀ x r, Valid x r → (Yes r ↔ L x))
    (cover : ∀ x,∃ j,j<N ∧ Valid x (proposed x j)) (x : A) :
    L x ↔ ∃ j,j<N ∧ Valid x (proposed x j) ∧ Yes (proposed x j) := by
  constructor
  · intro h
    obtain ⟨j,hj,hv⟩:=cover x
    exact ⟨j,hj,hv,(sound x _ hv).mpr h⟩
  · rintro ⟨j,_,hv,hy⟩
    exact (sound x _ hv).mp hy

theorem case_neutral_disjunction (PCM PNP sep PosNP NegNP : Prop)
    (hPCM : PCM) (hdisj : PNP ∨ sep)
    (hPositive : PCM → NegNP)
    (hStandard : PNP → PosNP) (hHull : sep → PosNP) :
    PosNP ∧ NegNP := by
  constructor
  · rcases hdisj with h|h
    · exact hStandard h
    · exact hHull h
  · exact hPositive hPCM

#print axioms count_bound
#print axioms count_recurrence
#print axioms pair_interval
#print axioms pair_injective
#print axioms canonical_row_unique
#print axioms verified_yes_selection
#print axioms case_neutral_disjunction
end R2401
