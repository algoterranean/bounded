import Std
namespace A2141
theorem quotient_zero_exact {V Q : Type} (zero : V) (qzero : Q)
 (add : V → V → V) (pi : V → Q) (P K : V → Prop)
 (hzero : pi zero = qzero)
 (hker : ∀ x, pi x = qzero → K x)
 (hself : ∀ x, add x x = zero)
 (period : ∀ x k, P x → K k → P (add x k)) :
  P zero ↔ ∃ x, P x ∧ pi x = qzero := by
 constructor
 · intro h
   exact ⟨zero,h,hzero⟩
 · intro h
   obtain ⟨x,hx,hp⟩ := h
   have hh := period x x hx (hker x hp)
   rwa [hself] at hh
theorem minkowski_period {V : Type} (add : V → V → V)
 (P Q K L : V → Prop)
 (hp : ∀ x k, P x → K k → P (add x k))
 (hq : ∀ y l, Q y → L l → Q (add y l))
 (commute : ∀ x y k l, add (add x k) (add y l) = add (add x y) (add k l))
 (x y k l : V) (hx : P x) (hy : Q y) (hk : K k) (hl : L l) :
 ∃ a b, P a ∧ Q b ∧ add a b = add (add x y) (add k l) := by
 exact ⟨add x k,add y l,hp x k hx hk,hq y l hy hl,commute x y k l⟩
theorem union_period {I V : Type} (add : V → V → V) (P : I → V → Prop)
 (K : V → Prop) (h : ∀ i x k, P i x → K k → P i (add x k))
 (x k : V) (hx : ∃ i, P i x) (hk : K k) : ∃ i, P i (add x k) := by
 obtain ⟨i,hi⟩ := hx
 exact ⟨i,h i x k hi hk⟩

theorem parallel_cosets {V : Type} (add : V → V → V) (K : V → Prop)
 (a b x : V) :
 (∃ v c : V × Bool, K v.1 ∧ x = add (if c.2 then b else a) v.1) →
 (∃ k, K k ∧ x = add a k) ∨ (∃ k, K k ∧ x = add b k) := by
 intro h
 obtain ⟨v,c,hk,hx⟩ := h
 cases hc : c.2
 · left; exact ⟨v.1,hk,by simpa [hc] using hx⟩
 · right; exact ⟨v.1,hk,by simpa [hc] using hx⟩
theorem sliced_cardinality (a b k : Nat) (ha : k ≤ a) (hb : k ≤ b) :
 2*k ≤ a+b := by omega
#print axioms quotient_zero_exact
#print axioms minkowski_period
#print axioms union_period
#print axioms parallel_cosets
#print axioms sliced_cardinality
end A2141
