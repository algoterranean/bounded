import Std

namespace ATG.BinomialRatio

/-- Pascal count. The second argument is allowed to exceed the first;
such values are zero. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_past (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose, ih k (by omega), ih (k+1) (by omega)]

/-- Pascal positivity in the valid sampling range. -/
theorem choose_pos (n k : Nat) (hk : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have h : k = 0 := by omega
    simp [h, choose]
  | succ n ih =>
    cases k with
    | zero => simp [choose]
    | succ k =>
      have h := ih k (by omega)
      rw [choose]
      omega

/-- Explicit enumeration of k-element subsets of the first n natural
numbers, writing each subset in descending order. -/
def subsets : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _+1 => []
  | n+1, k+1 => (subsets n k).map (fun t => n::t) ++ subsets n (k+1)

theorem subsets_length (n k : Nat) : (subsets n k).length = choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [subsets, List.length_append, List.length_map, ih, choose]

/-- Canonical subset enumeration: exactly the strictly descending lists
of length k with entries below n occur, so no unordered-set multiplicity
is hidden in the Pascal recursion. -/
theorem subsets_mem (n k : Nat) (t : List Nat) :
    t ∈ subsets n k ↔
    t.length = k ∧ t.Pairwise (fun a b => b<a) ∧
    (∀ a, a ∈ t → a<n) := by
  induction n generalizing k t with
  | zero =>
    cases k with
    | zero => cases t <;> simp [subsets, List.length_eq_zero_iff]
    | succ k =>
      simp only [subsets, List.not_mem_nil, false_iff, not_and]
      intro hlen _ hb
      cases t with
      | nil => simp at hlen
      | cons a t => have h := hb a (by simp); omega
  | succ n ih =>
    cases k with
    | zero => cases t <;> simp [subsets, List.length_eq_zero_iff]
    | succ k =>
      constructor
      · intro hm
        rw [subsets, List.mem_append] at hm
        cases hm with
        | inl hm =>
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
          obtain ⟨hl, hsorted, hb⟩ := (ih k u).mp hu
          refine ⟨by simp [hl], List.pairwise_cons.mpr ⟨hb, hsorted⟩, ?_⟩
          intro a ha
          rcases List.mem_cons.mp ha with h|h
          · omega
          · have h' := hb a h
            omega
        | inr hm =>
          obtain ⟨hl, hs, hb⟩ := (ih (k+1) t).mp hm
          exact ⟨hl, hs, fun a ha => Nat.lt_succ_of_lt (hb a ha)⟩
      · rintro ⟨hl, hs, hb⟩
        rw [subsets, List.mem_append]
        cases t with
        | nil => simp at hl
        | cons a u =>
          have ha := hb a (by simp)
          obtain ⟨hu, hsu⟩ := List.pairwise_cons.mp hs
          have hlen : u.length = k := by simpa using hl
          by_cases heq : a = n
          · subst a
            exact Or.inl (List.mem_map.mpr ⟨u, (ih k u).mpr ⟨hlen, hsu, hu⟩, rfl⟩)
          · have han : a<n := by omega
            refine Or.inr ((ih (k+1) (a::u)).mpr ⟨hl, hs, ?_⟩)
            intro x hx
            rcases List.mem_cons.mp hx with hx|hx
            · omega
            · have hxu := hu x hx
              omega

theorem subsets_nodup (n k : Nat) : (subsets n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [subsets]
  | succ n ih =>
    cases k with
    | zero => simp [subsets]
    | succ k =>
      rw [subsets, List.nodup_append]
      refine ⟨?_, ih (k+1), ?_⟩
      · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
        apply (List.nodup_iff_pairwise_ne.mp (ih k)).imp
        intro a b hn heq
        exact hn (List.cons.inj heq).2
      · intro a ha b hb heq
        obtain ⟨u, _, hu⟩ := List.mem_map.mp ha
        have hnmem : n ∈ a := by rw [← hu]; simp
        have hnlt := (subsets_mem n (k+1) b).mp hb
        have h := hnlt.2.2 n (heq ▸ hnmem)
        omega

/-- The pointed-subset identity: choosing k+1 points and marking one
has exactly the same Pascal count as first choosing the point and then
k others. The arithmetic proof uses only Pascal recursion. -/
theorem pointed (n k : Nat) :
    (k+1)*choose (n+1) (k+1) = (n+1)*choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k =>
      simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      simp only [Nat.zero_add, Nat.one_mul, choose_zero] at h
      simp only [Nat.zero_add, Nat.one_mul]
      change choose (n+1) 0 + choose (n+1) 1 = (n+1+1)*choose (n+1) 0
      rw [choose_zero, Nat.mul_one, h]
      omega
    | succ k =>
      have h1 := ih k
      have h2 := ih (k+1)
      calc
        (k+1+1)*choose (n+1+1) (k+1+1) =
            (k+1)*choose (n+1) (k+1) +
            choose (n+1) (k+1) +
            (k+1+1)*choose (n+1) (k+1+1) := by
          rw [choose, Nat.mul_add, Nat.add_mul, Nat.one_mul]
        _ = (n+1)*choose n k + choose (n+1) (k+1) +
            (n+1)*choose n (k+1) := by rw [h1,h2]
        _ = (n+1)*(choose n k+choose n (k+1)) + choose (n+1) (k+1) := by
          rw [Nat.mul_add]
          ac_rfl
        _ = (n+1)*choose (n+1) (k+1) + choose (n+1) (k+1) := rfl
        _ = (n+1+1)*choose (n+1) (k+1) := by simp only [Nat.add_mul, Nat.one_mul]

/-- One-step count identity in subtraction form. -/
theorem pointed_sub (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    n*choose (n-1) (k-1) = k*choose n k := by
  cases n with
  | zero => omega
  | succ n =>
    cases k with
    | zero => omega
    | succ k => simpa using (pointed n k).symm

/-- Monotonicity of the one-step sampling fraction under removing the
same already chosen number of points from numerator and denominator. -/
theorem shifted_cross (N l s : Nat) (hl : l ≤ N) :
    N*(l-s) ≤ l*(N-s) := by
  by_cases hs : s ≤ l
  · rw [Nat.mul_sub, Nat.mul_sub]
    have h := Nat.mul_le_mul_right s hl
    rw [Nat.mul_comm N l]
    omega
  · have : l-s=0 := by omega
    simp [this]

/-- For s marked distinct points, the ratio of the Pascal counts of
subsets containing all marked points to all l-subsets is at most
(l/N)^s, expressed without division or real arithmetic. -/
theorem binomial_ratio (N l s : Nat) (hl : l ≤ N) (hs : s ≤ l) :
    N^s*choose (N-s) (l-s) ≤ l^s*choose N l := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ l := by omega
    have hn : 0 < N-s := by omega
    have hlt : 0 < l-s := by omega
    have hprev := ih hs'
    have hstep := pointed_sub (N-s) (l-s) hn hlt
    have hshift := shifted_cross N l s hl
    have hnsub : N-(s+1) = N-s-1 := by omega
    have hlsub : l-(s+1) = l-s-1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      (N-s)*(N^(s+1)*choose (N-(s+1)) (l-(s+1))) =
        (N^s*N)*((N-s)*choose (N-s-1) (l-s-1)) := by
          rw [hnsub, hlsub, Nat.pow_succ]
          ac_rfl
      _ = (N^s*N)*((l-s)*choose (N-s) (l-s)) := by rw [hstep]
      _ = (N*(l-s))*(N^s*choose (N-s) (l-s)) := by ac_rfl
      _ ≤ (l*(N-s))*(l^s*choose N l) := Nat.mul_le_mul hshift hprev
      _ = (N-s)*(l^(s+1)*choose N l) := by rw [Nat.pow_succ]; ac_rfl

/-- Algebraic combination with Z369: if the scaled bad incidence count
is bounded by the number of slots times the Pascal count for s recovered
free paths, the resulting probability is bounded by the claimed
per-path factor, without division. C is the advice-charge per path. -/
theorem switching_probability (N l s r C B R : Nat)
    (hNl : l ≤ N) (hsl : s ≤ l)
    (incidence : B*choose N l ≤
       2*l^(r*s)*R*(C^s*choose (N-s) (l-s))) :
    B*N^s ≤ 2*R*(C*l^(r+1))^s := by
  have hratio := binomial_ratio N l s hNl hsl
  have hi := Nat.mul_le_mul_right (N^s) incidence
  apply Nat.le_of_mul_le_mul_right _ (choose_pos N l hNl)
  calc
    B*N^s*choose N l = (B*choose N l)*N^s := by ac_rfl
    _ ≤ (2*l^(r*s)*R*(C^s*choose (N-s) (l-s)))*N^s := hi
    _ = (2*l^(r*s)*R*C^s)*(N^s*choose (N-s) (l-s)) := by ac_rfl
    _ ≤ (2*l^(r*s)*R*C^s)*(l^s*choose N l) := Nat.mul_le_mul_left _ hratio
    _ = 2*R*(C*l^(r+1))^s*choose N l := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.add_mul, Nat.one_mul, Nat.pow_add]
      ac_rfl

end ATG.BinomialRatio
#print axioms ATG.BinomialRatio.switching_probability
