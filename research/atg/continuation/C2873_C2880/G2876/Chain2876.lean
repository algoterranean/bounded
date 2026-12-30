import Std
namespace ATG.Chain2876

-- Monotone chain on any interval with no active selector.
theorem propagate (f : Nat → Bool) (a b : Nat) (h : a ≤ b)
    (hs : ∀ k, a≤k → k<b → f k=true → f (k+1)=true)
    (ha : f a=true) : f b=true := by
  induction b with
  | zero =>
    have e : a=0 := by omega
    simpa [e] using ha
  | succ b ih =>
    by_cases hab : a≤b
    · exact hs b hab (by omega) (ih hab (fun k h1 h2 h3 => hs k h1 (by omega) h3))
    · have e : a=b+1 := by omega
      simpa [e] using ha

-- Chain with a single permitted break has exactly the true-prefix,
-- false-suffix assignment, no unconstrained boundary multiplicity.
theorem unique_break (f : Nat → Bool) (n j : Nat) (hj : j<n)
    (h0 : f 0=true) (hn : f n=false)
    (hstep : ∀ k, k<n → k≠j → f k=true → f (k+1)=true) :
    ∀ i, i≤n → f i = decide (i≤j) := by
  intro i hi
  by_cases hij : i≤j
  · simp only [hij,decide_true]
    exact propagate f 0 i (by omega)
      (fun k h1 h2 h3 => hstep k (by omega) (by omega) h3) h0
  · simp only [hij,decide_false]
    cases hfi : f i with
    | false => rfl
    | true =>
      have hfn := propagate f i n hi
        (fun k h1 h2 h3 => hstep k h2 (by omega) h3) hfi
      rw [hn] at hfn
      contradiction

-- The explicit chain break is legal at every other position.
theorem break_step (j k : Nat) (h : k≠j)
    (hk : decide (k≤j)=true) : decide (k+1≤j)=true := by
  have hle := of_decide_eq_true hk
  exact decide_eq_true (by omega)

-- Combinatorial factor-ratio recovery arithmetic, independent of which copy
-- is affected.  If weighted digits have independent factors, exact ratio.
theorem ratio_recover (A good total : Nat) (hA : A>0) (hT : total>0) :
    (total*(A*good))/(A*total)=good := by
  have h : A*total>0 := Nat.mul_pos hA hT
  have he : total*(A*good)=good*(A*total) := by 
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [he,Nat.mul_div_cancel _ h]

#print axioms propagate
#print axioms unique_break
#print axioms break_step
#print axioms ratio_recover
end ATG.Chain2876
