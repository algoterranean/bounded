import Lean
namespace EqualPowerSelection

-- The two mathematical inputs are kept explicit: finite proof support and
-- exclusion of an omitted probe from any finite set of the other probes.
variable {Index : Type} {Sent : Type}
variable (Th : (Index → Prop) → Sent → Prop) (probe : Index → Sent)
variable (mono : ∀ S T, (∀ i, S i → T i) → ∀ a, Th S a → Th T a)
variable (own : ∀ S i, S i → Th S (probe i))
variable (finiteSupport : ∀ S a, Th S a →
  ∃ L : List Index, (∀ i, i ∈ L → S i) ∧ Th (fun i => i ∈ L) a)
variable (finiteExclusion : ∀ (L : List Index) i, i ∉ L →
  ¬Th (fun j => j ∈ L) (probe i))

include own finiteSupport finiteExclusion in
theorem exact_probe (S : Index → Prop) (i : Index) :
    Th S (probe i) ↔ S i := by
  constructor
  · intro h
    obtain ⟨L, hL, hp⟩ := finiteSupport S (probe i) h
    by_cases hi : S i
    · exact hi
    · exact False.elim (finiteExclusion L i (fun hm => hi (hL i hm)) hp)
  · exact own S i

include mono own finiteSupport finiteExclusion in
theorem exact_order (S T : Index → Prop) :
    (∀ a, Th S a → Th T a) ↔ (∀ i, S i → T i) := by
  constructor
  · intro h i hi
    exact (exact_probe Th probe own finiteSupport finiteExclusion T i).mp
      (h (probe i) (own S i hi))
  · exact mono S T

include mono own finiteSupport finiteExclusion in
theorem strict_distinct (S T : Index → Prop) (i : Index)
    (hs : S i) (ht : ¬T i) :
    ¬(∀ a, Th S a → Th T a) := by
  intro h
  exact ht ((exact_order Th probe mono own finiteSupport finiteExclusion S T).mp h i hs)

#print axioms exact_probe
#print axioms exact_order
#print axioms strict_distinct

-- The numerical inequality underlying model-independent information cost.
-- A pair (w,k) describes a fiber containing w profiles with k fixed bits.
def weighted : List (Nat × Nat) → Nat
  | [] => 0
  | (w,k) :: fs => w * 2^k + weighted fs

def tailMass (t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (w,k) :: fs => (if t ≤ k then w else 0) + tailMass t fs

theorem weighted_bound (fs : List (Nat × Nat)) (n : Nat)
    (h : ∀ z, z ∈ fs → z.1 * 2^z.2 ≤ 2^n) :
    weighted fs ≤ fs.length * 2^n := by
  induction fs with
  | nil => simp [weighted]
  | cons z fs ih =>
    obtain ⟨w,k⟩ := z
    have head : w * 2^k ≤ 2^n := h (w,k) (by simp)
    have tail : weighted fs ≤ fs.length * 2^n :=
      ih (fun z hz => h z (by simp [hz]))
    simp only [weighted, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem mass_bound (fs : List (Nat × Nat)) (t : Nat) :
    2^t * tailMass t fs ≤ weighted fs := by
  induction fs with
  | nil => simp [tailMass, weighted]
  | cons z fs ih =>
    obtain ⟨w,k⟩ := z
    by_cases h : t ≤ k
    · have hpow : 2^t ≤ 2^k := Nat.pow_le_pow_right (by decide) h
      have hprod : 2^t * w ≤ w * 2^k := by
        rw [Nat.mul_comm (2^t) w]
        exact Nat.mul_le_mul_left w hpow
      simp only [tailMass, weighted, if_pos h, Nat.mul_add]
      omega
    · simp only [tailMass, weighted, if_neg h, Nat.zero_add]
      omega

theorem advice_tail (fs : List (Nat × Nat)) (n b c : Nat)
    (h : ∀ z, z ∈ fs → z.1 * 2^z.2 ≤ 2^n)
    (hcount : fs.length ≤ 2^b) :
    2^c * tailMass (b+c) fs ≤ 2^n := by
  have hm := mass_bound fs (b+c)
  have hw := weighted_bound fs n h
  have hh : fs.length * 2^n ≤ 2^b * 2^n := Nat.mul_le_mul_right (2^n) hcount
  have hh2 : 2^(b+c) * tailMass (b+c) fs ≤ 2^b * 2^n :=
    Nat.le_trans hm (Nat.le_trans hw hh)
  rw [Nat.pow_add, Nat.mul_assoc] at hh2
  exact Nat.le_of_mul_le_mul_left hh2 (Nat.pow_pos (by decide))

#print axioms weighted_bound
#print axioms mass_bound
#print axioms advice_tail
end EqualPowerSelection

namespace EqualPowerSelection.Cube

/-- A partial binary profile: none means no fixed value at this coordinate. -/
def completions : List (Option Bool) → List (List Bool)
  | [] => [[]]
  | some b :: rest => (completions rest).map (List.cons b)
  | none :: rest =>
    (completions rest).map (List.cons false) ++ (completions rest).map (List.cons true)

def free : List (Option Bool) → Nat
  | [] => 0
  | some _ :: rest => free rest
  | none :: rest => 1 + free rest

theorem completion_count (pattern : List (Option Bool)) :
    (completions pattern).length = 2 ^ free pattern := by
  induction pattern with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | some b =>
      simp [completions, free, ih]
    | none =>
      simp only [completions, List.length_append, List.length_map, free, ih, Nat.pow_add]
      omega

theorem consMap_nodup (b : Bool) (xs : List (List Bool)) (h : xs.Nodup) :
    (xs.map (List.cons b)).Nodup := by
  change List.Pairwise (fun a b => a ≠ b) (xs.map (List.cons b))
  rw [List.pairwise_map]
  exact h.imp (fun hab he => hab (List.cons.inj he).2)

theorem completion_nodup (pattern : List (Option Bool)) :
    (completions pattern).Nodup := by
  induction pattern with
  | nil => simp [completions]
  | cons b rest ih =>
    cases b with
    | some b =>
      simp only [completions]
      exact consMap_nodup b _ ih
    | none =>
      simp only [completions, List.nodup_append]
      refine ⟨consMap_nodup false _ ih, consMap_nodup true _ ih, ?_⟩
      intro x hx y hy he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
      cases he

theorem subset_length (xs ys : List (List Bool)) (hn : xs.Nodup)
    (hs : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    have hmem : x ∈ ys := hs x (by simp)
    have ht : ∀ y, y ∈ xs → y ∈ ys.erase x := by
      intro y hy
      have hne : y ≠ x := fun he => hh.1 (he ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hs y (by simp [hy]))
    have hh2 := ih (ys.erase x) hh.2 ht
    rw [List.length_erase_of_mem hmem] at hh2
    have hpos : 0 < ys.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

theorem free_le (p : List (Option Bool)) : free p ≤ p.length := by
  induction p with
  | nil => simp [free]
  | cons x xs ih =>
    cases x <;> simp [free] <;> omega

theorem fiber_bound (p : List (Option Bool)) (fiber : List (List Bool))
    (hn : fiber.Nodup) (hs : ∀ x, x ∈ fiber → x ∈ completions p) :
    fiber.length * 2^(p.length - free p) ≤ 2^p.length := by
  have hlen := subset_length fiber (completions p) hn hs
  rw [completion_count] at hlen
  have hm := Nat.mul_le_mul_right (2^(p.length-free p)) hlen
  rw [← Nat.pow_add, Nat.add_sub_of_le (free_le p)] at hm
  exact hm

#print axioms subset_length
#print axioms fiber_bound
#print axioms completion_count
#print axioms completion_nodup
end EqualPowerSelection.Cube
