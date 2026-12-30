import Std
namespace ROOT1335

theorem small_nodup_len (m : Nat) (xs : List Nat) (nd : xs.Nodup)
    (small : ∀ i ∈ xs, i < m) : xs.length ≤ m := by
  induction m generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons a l =>
      have h := small a (by simp)
      omega
  | succ m ih =>
    by_cases hm : m ∈ xs
    · have he : (xs.erase m).Nodup := nd.erase m
      have hb : ∀ i ∈ xs.erase m, i < m := by
        intro i hi
        have h1 := small i (List.mem_of_mem_erase hi)
        have hne : i ≠ m := by
          intro h
          subst i
          exact nd.not_mem_erase hi
        omega
      have hlen := ih (xs.erase m) he hb
      have hen := List.length_erase_of_mem hm
      omega
    · have hb : ∀ i ∈ xs, i < m := by
        intro i hi
        have h1 := small i hi
        have hne : i ≠ m := by intro he; subst i; exact hm hi
        omega
      have hlen := ih xs nd hb
      omega

theorem fresh_raw_key_new_index {K : Type} (g : Nat → K) (xs : List Nat)
    (n : Nat) (fresh : g n ∉ xs.map g) : n ∉ xs := by
  intro hn
  exact fresh (List.mem_map.mpr ⟨n,hn,rfl⟩)

theorem patch_nodup {K : Type} (g : Nat → K) (xs : List Nat)
    (n : Nat) (nd : xs.Nodup) (fresh : g n ∉ xs.map g) :
    (n :: xs).Nodup := List.nodup_cons.mpr ⟨fresh_raw_key_new_index g xs n fresh,nd⟩

/-- If a bounded patch sequence always finds a fresh small index, its
    (m+1)th patch violates the exact finite cardinality bound. -/
theorem no_all_small_patches (m : Nat) (xs : List Nat)
    (nd : xs.Nodup) (num : m < xs.length) :
    ∃ i ∈ xs, m ≤ i := by
  classical
  by_cases h : ∃ i ∈ xs, m ≤ i
  · exact h
  · have hsmall : ∀ i ∈ xs, i < m := by
      intro i hi
      apply Nat.lt_of_not_ge
      intro hge
      exact h ⟨i,hi,hge⟩
    have hlen := small_nodup_len m xs nd hsmall
    omega

/-- Logical inverse enumeration lemma: any successful future output
    with input within the charged search bound is a candidate in the inverse menu. -/
theorem inverse_menu {W : Type} (B : Nat → Nat × W)
    (V : Nat → W → Prop) (n cap m : Nat)
    (hm : m ≤ cap) (key : (B m).1 = n) (valid : V n (B m).2) :
    ∃ a ∈ (List.range (cap+1)).map B, a.1 = n ∧ V n a.2 := by
  refine ⟨B m, List.mem_map.mpr ⟨m, ?_, rfl⟩, key,valid⟩
  exact List.mem_range.mpr (by omega)

/-- Finite many unary families, each with m small indices, can be
charged to a single budget k*m. -/
theorem pair_index_bound (k m j n : Nat) (hj : j < k) (hn : n < m) :
    j*m+n < k*m := by
  have hm : 0 < m := by omega
  have h1 : (j+1)*m ≤ k*m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem collision_same_pair (m j n j' n' : Nat) (hn : n < m) (hn' : n' < m)
    (he : j*m+n = j'*m+n') : j = j' ∧ n = n' := by
  by_cases h : j = j'
  · subst j'
    exact ⟨rfl,by omega⟩
  · rcases Nat.lt_or_gt_of_ne h with hl | hg
    · have h1 : (j+1)*m ≤ j'*m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul,Nat.one_mul] at h1
      omega
    · have h1 : (j'+1)*m ≤ j*m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul,Nat.one_mul] at h1
      omega

#print axioms pair_index_bound
#print axioms collision_same_pair
#print axioms small_nodup_len
#print axioms fresh_raw_key_new_index
#print axioms patch_nodup
#print axioms no_all_small_patches
#print axioms inverse_menu
end ROOT1335
