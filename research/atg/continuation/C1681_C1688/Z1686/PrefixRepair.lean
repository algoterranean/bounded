import Std
namespace Z1686

def path (w : List Bool) : List (List Bool) :=
  (List.range (w.length + 1)).map (fun k => w.take k)

theorem witnessed_prefix_mem (w a : List Bool)
    (h : a.length ≤ w.length) (ha : w.take a.length = a) : a ∈ path w := by
  exact List.mem_map.mpr ⟨a.length, List.mem_range.mpr (by omega), ha⟩

theorem patch_full_path_fresh {K : Type} (key : Nat → List Bool → K)
    (T : List K) (old : List (Nat × List Bool)) (n : Nat) (w a : List Bool)
    (cover : ∀ p ∈ old, ∀ q ∈ path p.2, key p.1 q ∈ T)
    (h : a.length ≤ w.length) (ha : w.take a.length = a)
    (fail : key n a ∉ T) : (n,w) ∉ old := by
  intro hp
  exact fail (cover (n,w) hp a (witnessed_prefix_mem w a h ha))

theorem patch_monotone_cover {K : Type} (key : Nat → List Bool → K)
    (T : List K) (old : List (Nat × List Bool)) (n : Nat) (w : List Bool)
    (cover : ∀ p ∈ old, ∀ q ∈ path p.2, key p.1 q ∈ T) :
    ∀ p ∈ (n,w)::old, ∀ q ∈ path p.2,
        key p.1 q ∈ T ++ (path w).map (key n) := by
  intro p hp q hq
  rw [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q,hq,rfl⟩))
  · exact List.mem_append.mpr (Or.inl (cover p hp q hq))

theorem small_pair_rank_bound (M b n k : Nat) (hn : n < M) (hk : k < b) :
    n*b+k < M*b := by
  have h := Nat.mul_le_mul_right b (show n+1 ≤ M by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem small_pair_rank_injective (b n n' k k' : Nat) (hk : k < b) (hk' : k' < b)
    (h : n*b+k = n'*b+k') : n=n' ∧ k=k' := by
  by_cases same : n=n'
  · subst n'
    exact ⟨rfl,by omega⟩
  · rcases Nat.lt_or_gt_of_ne same with lt | gt
    · have hh := Nat.mul_le_mul_right b (show n+1 ≤ n' by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right b (show n'+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega

#print axioms witnessed_prefix_mem
#print axioms patch_full_path_fresh
#print axioms patch_monotone_cover
#print axioms small_pair_rank_bound
#print axioms small_pair_rank_injective
end Z1686
