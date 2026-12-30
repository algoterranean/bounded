import Std
namespace A1853

/-- One uniformly reflected open family covers each actual qualifying value. -/
theorem family_reflection {K A B S : Type}
    (Q : K → A → Prop) (Token : K → B → S → Prop)
    (master : ∀ k a b, Q k a → ∃ s, Token k b s)
    (k : K) (a : A) (b : B) (h : Q k a) : ∃ s, Token k b s :=
  master k a b h

/-- An actual indexed projection through the one aggregate suffices for safety. -/
theorem aggregate_negative {I G W V : Type}
    (Lookup : I → G) (Valid : I → Prop) (Guard : G → Prop)
    (Sat : G → W → Prop) (AggSat : V → Prop)
    (guardedNegative : ∀ G, Guard G → ∀ w, ¬ Sat G w)
    (allGuard : ∀ i, Valid i → Guard (Lookup i))
    (project : ∀ v, AggSat v → ∃ i w, Valid i ∧ Sat (Lookup i) w) :
    ∀ v, ¬ AggSat v := by
  intro v hv
  obtain ⟨i,w,hi,hw⟩ := project v hv
  exact guardedNegative (Lookup i) (allGuard i hi) w hw

/-- Exact index-map plus a cut witness transports to the common aggregate. -/
theorem aggregate_transport {I J H W V : Type}
    (Hf : I → H) (L : J → H) (Sel : I → Prop) (Valid : J → Prop)
    (j : I → J) (Sat : H → W → Prop) (F : V → Prop) (Agg : V → Prop)
    (hcut : ∀ v, F v → ∃ i w, Sel i ∧ Sat (Hf i) w)
    (mapCheck : ∀ i, Sel i → Valid (j i) ∧ Hf i = L (j i))
    (lift : ∀ i w, Valid i → Sat (L i) w → ∃ v, Agg v) :
    (∀ v, ¬ Agg v) → ∀ v, ¬ F v := by
  intro hn v hv
  obtain ⟨i,w,hi,hw⟩ := hcut v hv
  obtain ⟨hj,heq⟩ := mapCheck i hi
  rw [heq] at hw
  obtain ⟨u,hu⟩ := lift (j i) w hj hw
  exact hn u hu

/-- Injective lookup excludes equality of a fresh index value with old-index values. -/
theorem new_lookup {I K : Type} (Old : I → Prop)
    (get : I → K) (unique : ∀ a b, get a = get b → a = b)
    (t : I) (ht : ¬ Old t) : ∀ a, Old a → get a ≠ get t := by
  intro a ha h
  have heq := unique a t h
  rw [heq] at ha
  exact ht ha

theorem finite_exclusion_aux (xs ys : List Nat) (h : xs.Nodup)
    (n : ys.length < xs.length) : ∃ i, i ∈ xs ∧ i ∉ ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp at n
    | cons x l => exact ⟨x, by simp, by simp⟩
  | cons a ys ih =>
    have he : ys.length < (xs.erase a).length := by
      rw [List.length_erase]
      simp only [List.length_cons] at n
      split <;> omega
    obtain ⟨i,hi,hn⟩ := ih (xs.erase a) (h.erase a) he
    have hm := h.mem_erase_iff.mp hi
    exact ⟨i, hm.2, by
      intro hb
      obtain heq | hmem := List.mem_cons.mp hb
      · exact hm.1 heq
      · exact hn hmem⟩

theorem finite_index_exclusion (n : Nat) (old : List Nat) (h : old.length < n) :
    ∃ i, i < n ∧ i ∉ old := by
  obtain ⟨i,hi,hn⟩ := finite_exclusion_aux (List.range n) old List.nodup_range
    (by simpa using h)
  exact ⟨i,List.mem_range.mp hi,hn⟩

#print axioms family_reflection
#print axioms aggregate_negative
#print axioms aggregate_transport
#print axioms new_lookup
#print axioms finite_exclusion_aux
#print axioms finite_index_exclusion
end A1853
