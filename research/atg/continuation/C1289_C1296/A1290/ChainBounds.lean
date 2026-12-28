import Std

namespace A1290

theorem exact_padding_tokens (n : Nat) (hn : 77 ≤ n) :
    ∃ a b : Nat, n = 8*a + 11*b := by
  let b := (3*n)%8
  have hb : b < 8 := Nat.mod_lt _ (by decide)
  have he : 11*b % 8 = n % 8 := by
    dsimp [b]
    omega
  let a := (n-11*b)/8
  refine ⟨a,b,?_⟩
  dsimp [a]
  omega

theorem exact_padding_bits (n : Nat) (hn : 231 ≤ n) (hd : n%3 = 0) :
    ∃ a b : Nat, n = 24*a + 33*b := by
  have h : 77 ≤ n/3 := by omega
  obtain ⟨a,b,hab⟩ := exact_padding_tokens (n/3) h
  exact ⟨a,b,by omega⟩

theorem stage_square_budget (n prev next C K : Nat)
    (hp : 0 < prev) (hn : n ≤ prev^C)
    (hk : C*2 ≤ K) (hs : prev^K ≤ next) : n^2 ≤ next := by
  calc
    n^2 ≤ (prev^C)^2 := Nat.pow_le_pow_left hn 2
    _ = prev^(C*2) := (Nat.pow_mul _ _ _).symm
    _ ≤ prev^K := Nat.pow_le_pow_right hp hk
    _ ≤ next := hs

#print axioms exact_padding_tokens
#print axioms exact_padding_bits
#print axioms stage_square_budget

end A1290
