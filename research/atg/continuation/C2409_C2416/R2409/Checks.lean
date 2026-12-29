import Std
namespace R2409

-- The finite standard fact transferred for the exact status vector.
theorem finite_cross (s : Nat → Bool) (n : Nat)
    (h0 : s 0=true) (hn : s n=false) :
    ∃ i, i<n ∧ s i=true ∧ s (i+1)=false := by
  induction n with
  | zero => simp_all
  | succ n ih =>
    cases he : s n with
    | false =>
      obtain ⟨i,hi,hp,hq⟩ := ih he
      exact ⟨i,by omega,hp,hq⟩
    | true => exact ⟨n,by omega,he,hn⟩

-- An actual maximum elapsed time is a uniform cap on all eligible records.
theorem cap_from_max {I : Type} (Term : I → Nat → Prop)
    (j : I) (T : Nat) (hmax : ∀ i t, Term i t → t≤T)
    (hj : Term j T) (uniq : ∀ i p q, Term i p → Term i q → p=q)
    (t : Nat) (paid : Term j t) :
    ∀ i k, Term i k → k≤t := by
  have eq : T=t := uniq j T t hj paid
  subst t
  exact hmax

-- Same deterministic code can never have opposite accepted terminal signs.
theorem same_code_rigidity {F R : Type} (No Yes : F → R → Prop)
    (Val : F → Prop) (uniq : ∀ f z z', No f z → Yes f z' → False)
    (positive : ∀ f, Val f → ∃ z,Yes f z) (f : F) (z : R)
    (oldNo : No f z) : ¬Val f := by
  intro hv
  obtain ⟨z',hy⟩:=positive f hv
  exact uniq f z z' oldNo hy

-- Pointwise correctness plus an actual index of every failure rules out
-- any rejected literal row in a packed scan; no collection assumed here.
theorem scan_equivalent {P : Type} (Good : P → Nat → Prop)
    (check : P → Prop) (bad : P → Nat) (n : Nat)
    (pass : ∀ p i,i<n → check p → Good p i)
    (fail : ∀ p, ¬check p → bad p<n ∧ ¬Good p (bad p))
    (p : P) : check p ↔ ∀ i, i<n → Good p i := by
  constructor
  · intro h i hi; exact pass p i hi h
  · intro h
    classical
    by_cases hc : check p
    · exact hc
    · obtain ⟨hb,hf⟩:=fail p hc
      exact False.elim (hf (h (bad p) hb))

-- One checked roster can be extended by exactly one supplied real witness.
theorem append_row {W : Type} (R : Nat → W → Prop)
    (a : List W) (ha : ∀ i (hi : i<a.length), R i a[i])
    (w : W) (hw : R a.length w) :
    ∀ i (hi : i<(a++[w]).length), R i (a++[w])[i] := by
  intro i hi
  by_cases h : i<a.length
  · simpa [List.getElem_append_left h] using ha i h
  · have he : i=a.length := by simp at hi;omega
    subst i
    simpa using hw

-- An ambient crossing at a represented point is already a crossing in the
-- submodel whenever strict status is reflected there.
theorem reflect_cross {I : Type} (Rep : I → Prop)
    (A H : I → Prop) (prev : I → I)
    (h : ∀ i,Rep i → (A i ↔ H i)) (i : I)
    (hi : Rep i) (hp : Rep (prev i)) (ha : A (prev i)) (hn : ¬A i) :
    H (prev i) ∧ ¬H i :=
  ⟨(h _ hp).mp ha,fun hy=>hn ((h _ hi).mpr hy)⟩

-- Exact checked status and terminal sign compatibility at the crossing.
theorem actual_cross_packet {I R : Type} (Valid : I → R → Prop)
    (Yes : R → Prop) (Status : I → Prop)
    (h : ∀ i r,Valid i r → (Yes r ↔ Status i))
    (i j : I) (r s : R) (hr : Valid i r) (hs : Valid j s)
    (hy : Yes r) (hn : ¬Yes s) : Status i ∧ ¬Status j :=
  ⟨(h _ _ hr).mp hy,fun hpos=>hn ((h _ _ hs).mpr hpos)⟩

#print axioms finite_cross
#print axioms cap_from_max
#print axioms same_code_rigidity
#print axioms scan_equivalent
#print axioms append_row
#print axioms reflect_cross
#print axioms actual_cross_packet
end R2409
