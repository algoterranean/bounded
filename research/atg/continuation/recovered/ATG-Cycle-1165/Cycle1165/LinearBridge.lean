import Std
set_option autoImplicit false
namespace Cycle1165

theorem pow_ge_base (b c : Nat) (hb : 1 ≤ b) (hc : 1 ≤ c) : b ≤ b^c := by
  have h := Nat.pow_le_pow_right hb hc
  simpa using h

theorem long_branch_budget (m n a c : Nat) (hm : m ≤ n)
    (ha : a ≤ m^c) (hc : 1 ≤ c) :
    m+a+n+2 ≤ 3*(n+2)^c := by
  have hn : n+2 ≤ (n+2)^c := pow_ge_base _ _ (by omega) hc
  have hp := Nat.pow_le_pow_left (by omega : m ≤ n+2) c
  have ha' := Nat.le_trans ha hp
  omega

theorem time_absorption (b c k u t : Nat) (hb : 2 ≤ b)
    (ht : t ≤ 2^u * (3*b^c)^k) :
    t ≤ b^(u+(c+2)*k) := by
  have hU := Nat.pow_le_pow_left hb u
  have h4 : 4 ≤ b^2 := by
    have h := Nat.pow_le_pow_left hb 2
    simpa using h
  have h3 : 3 ≤ b^2 := by omega
  have h3m : 3*b^c ≤ b^(c+2) := by
    have h := Nat.mul_le_mul_right (b^c) h3
    rw [Nat.pow_add,Nat.mul_comm (b^c) (b^2)]
    exact h
  have hK := Nat.pow_le_pow_left h3m k
  have hh := Nat.mul_le_mul hU hK
  rw [← Nat.pow_mul, ← Nat.pow_add] at hh
  exact Nat.le_trans ht hh

theorem prefix_plus_two (m n c : Nat) (hm : 2 ≤ m) (hn : n ≤ m^c) :
    n+2 ≤ m^(c+2) := by
  have h1 : 1 ≤ m^c := by
    have h := Nat.pow_le_pow_left (by omega : 1 ≤ m) c
    simpa using h
  have h4 : 4 ≤ m^2 := by
    have h := Nat.pow_le_pow_left hm 2
    simpa using h
  have h := Nat.mul_le_mul_left (m^c) h4
  rw [Nat.pow_add]
  omega

theorem query_horizon (m n j p : Nat) (hm : 2 ≤ m) (hn : n ≤ m^j) :
    (n+2)^p ≤ m^((j+2)*p) := by
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (prefix_plus_two m n j hm hn) p

theorem combined_code_horizon (m e C q p : Nat) (hm : 2 ≤ m) (he : e ≤ m^C) :
    ((e+2)^q+2)^p ≤ m^(((C+2)*q+2)*p) :=
  query_horizon m ((e+2)^q) ((C+2)*q) p hm (query_horizon m e C q hm he)

def hybrid {A : Type} (len : A → Nat) (m : Nat)
    (short long : A → Bool) (F : A) : Bool :=
  if len F ≤ m then short F else long F

theorem hybrid_correct {A : Type} (len : A → Nat) (m U : Nat)
    (truth short long : A → Bool)
    (hs : ∀ F, len F ≤ m → short F = truth F)
    (hl : ∀ F, m < len F → len F ≤ U → long F = truth F)
    (F : A) (hF : len F ≤ U) : hybrid len m short long F = truth F := by
  unfold hybrid
  split
  · rename_i h
    exact hs F h
  · rename_i h
    exact hl F (Nat.lt_of_not_ge h) hF

#print axioms pow_ge_base
#print axioms long_branch_budget
#print axioms time_absorption
#print axioms prefix_plus_two
#print axioms query_horizon
#print axioms combined_code_horizon
#print axioms hybrid_correct
end Cycle1165
