import Std
namespace R2345

theorem projected_lengths_injective {I W : Type}
    (m : I → Nat) (len : W → Nat)
    (injective : ∀ i j, m i = m j → i = j)
    (i j : I) (x : W) (hi : len x = m i) (hj : len x = m j) :
    i = j := injective i j (hi.symm.trans hj)

theorem capital_count (bets i C : Nat)
    (h : 2^bets ≤ 2^(i+C)) : bets ≤ i+C := by
  by_cases h2 : bets ≤ i+C
  · exact h2
  · have h' : i+C < bets := by omega
    have hh : 2^(i+C) < 2^bets := Nat.pow_lt_pow_right (by decide) h'
    omega

theorem cold_bound (early later N i C : Nat)
    (he : early ≤ N) (hl : later ≤ i+C) :
    early+later ≤ N+i+C := by omega

theorem owner_conflict {F W : Type} (Q : Nat → F → Prop)
    (Val : F → W → Prop) (h : Nat → W) (n : Nat) (f : F)
    (accept : Q n f) (wgood : Val f (h n)) :
    ∃ g, Q n g ∧ Val g (h n) := ⟨f,accept,wgood⟩

theorem fixed_finder_excludes_negative {F W : Type}
    (Q : Nat → F → Prop) (Val : F → W → Prop)
    (h : Nat → W) (g : Nat → F) (n : Nat)
    (late : Val (g n) (h n))
    (safe : ∀ f, Q n f → ¬Val f (h n)) :
    ¬Q n (g n) := fun accept => safe (g n) accept late

theorem distinct_owner_hit {P A I : Type} (idx : P → I)
    (Good : P → A → Prop) (labels : List A) (p : P)
    (covered : ∃ a, a ∈ labels ∧ Good p a) :
    ∃ a, a ∈ labels ∧ ∃ q, idx q = idx p ∧ Good q a := by
  obtain ⟨a,ha,hg⟩ := covered
  exact ⟨a,ha,p,rfl,hg⟩

theorem count_rank (N r B : Nat) (h : N ≤ r*B) (pos : 0 < B) :
    (N+B-1)/B ≤ r := by
  have he : N+B-1 < (r+1)*B := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv := (Nat.div_lt_iff_lt_mul pos).2 he
  omega

def sumN : List Nat → Nat
  | [] => 0
  | x::xs => x+sumN xs

theorem bounded_capacity (xs : List Nat) (B : Nat)
    (hb : ∀ n, n ∈ xs → n ≤ B) :
    sumN xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [sumN]
  | cons n xs ih =>
    have hn := hb n List.mem_cons_self
    have hs := ih (fun x hx => hb x (List.mem_cons_of_mem n hx))
    simp only [sumN,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem finite_capacity_rank (xs : List Nat) (N B : Nat)
    (cover : N ≤ sumN xs) (hb : ∀ n, n ∈ xs → n ≤ B) :
    N ≤ xs.length * B := Nat.le_trans cover (bounded_capacity xs B hb)

#print axioms projected_lengths_injective
#print axioms capital_count
#print axioms cold_bound
#print axioms owner_conflict
#print axioms fixed_finder_excludes_negative
#print axioms distinct_owner_hit
#print axioms count_rank
#print axioms bounded_capacity
#print axioms finite_capacity_rank
end R2345
