import PaperII
namespace D2882
open ATG.PaperII

/-- Every positive-data seed is expanded at most twice. Count is physical
multiset count before duplicate clauses, not number of distinct supports. -/
theorem descendant_bound (K r : Nat) (hK : 1≤K) (hr : r≤2) :
    K^r ≤ K^2 := Nat.pow_le_pow_right hK hr

theorem total_descendant_bound (K : Nat) (sizes : List Nat)
    (hlen : sizes.length ≤ K) (hs : ∀ x ∈ sizes, x≤K^2) :
    sizes.sum ≤ K^3 := by
  have h : sizes.sum ≤ sizes.length * K^2 := by
    induction sizes with
    | nil => simp
    | cons x xs ih =>
      have hx := hs x (by simp)
      have hxs := ih (by simp at hlen;omega) (fun y hy => hs y (List.mem_cons_of_mem _ hy))
      simp only [List.sum_cons,List.length_cons,Nat.add_mul]
      omega
  apply Nat.le_trans h
  rw [show K^3=K*K^2 from by rw [Nat.pow_succ,Nat.mul_comm]]
  exact Nat.mul_le_mul_right (K^2) hlen

/-- Distinct supports may erase duplicate selector literals, but singleton
j after cleanup requires every chosen negative label to have been j. -/
theorem unique_singleton_path (j : Nat) (choices : List Nat)
    (h : ∀ x ∈ choices, x=j) : choices = List.replicate choices.length j := by
  induction choices with
  | nil => rfl
  | cons x xs ih =>
    rw [h x (by simp),List.length_cons,List.replicate_succ,
      ih (fun y hy => h y (by simp [hy]))]
    simp

def longOr (tail : List Nat) : List Literal := tail.map (fun i => ⟨i,true⟩)
def negative (extra : List Nat) : List Literal := extra.map (fun i => ⟨i,false⟩)

/-- Any NONUNIT negative pivot clause introduces another negative
selector into the long OR resolvent; if that selector remains in tail,
literal Czerner cleanup deletes the tautological clause. -/
theorem nonunit_taut (tail extra : List Nat) (h : extra ≠ [])
    (sub : ∀ i ∈ extra, i∈tail) :
    ∃ i, (⟨i,true⟩ : Literal) ∈ longOr tail ++ negative extra ∧
      (⟨i,false⟩ : Literal) ∈ longOr tail ++ negative extra := by
  cases extra with
  | nil => contradiction
  | cons x xs =>
    refine ⟨x,?_,?_⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,sub x (by simp),rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨x,by simp,rfl⟩))

theorem unit_resolvent (tail : List Nat) : longOr tail ++ negative [] = longOr tail := by simp [negative]

#print axioms descendant_bound
#print axioms total_descendant_bound
#print axioms unique_singleton_path
#print axioms nonunit_taut
#print axioms unit_resolvent
end D2882
