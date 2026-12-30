import Std
namespace FixedChecker

theorem tagged_generator_safe {P X A V : Type}
    (accept : P → X → A → Prop) (valid : A → V → Prop)
    (good : P → Prop)
    (localSound : ∀ p x a, good p → accept p x a → ∀ v, valid a v)
    (p : P) (hp : good p) (x : X) (a : A)
    (ha : accept p x a) : ∀ v, valid a v :=
  localSound p x a hp ha

theorem fixed_code_fragment {T E P U : Type}
    (e : E) (Sat : T → E → P → U → Prop)
    (fragments : ∀ t, ∃ p u, Sat t e p u) :
    ∀ t, ∃ p u, Sat t e p u := fragments

theorem fixed_code_endpoint {P F C : Type}
    (accept : P → F → C → Prop) (cap : F → C → Prop)
    (unsat : F → Prop) (p : P)
    (complete : ∀ f, unsat f → ∃ c, accept p f c ∧ cap f c)
    (safe : ∀ f c, accept p f c → unsat f) :
    ∀ f, unsat f ↔ ∃ c, accept p f c ∧ cap f c := by
  intro f
  constructor
  · exact complete f
  · intro h
    obtain ⟨c,hc,_⟩ := h
    exact safe f c hc

theorem immediate_cap (L B d k : Nat)
    (hb : 2 ≤ B) (hl : L ≤ 2^k) (hk : k ≤ d) :
    L ≤ B^d := by
  exact Nat.le_trans hl (Nat.le_trans (Nat.pow_le_pow_right (by decide) hk)
    (Nat.pow_le_pow_left hb d))

theorem wrapper_safe {E P U F C C' : Type}
    (old : E → P → F → C → Prop) (cap : U → F → C → Prop)
    (new : E → P → U → F → C' → Prop) (proj : C' → C) (unsat : F → Prop)
    (sound : ∀ e p u f c', new e p u f c' →
      old e p f (proj c') ∧ cap u f (proj c'))
    (oldSafe : ∀ e p u f c, old e p f c → cap u f c → unsat f)
    (e : E) (p : P) (u : U) (f : F) (c' : C')
    (h : new e p u f c') : unsat f := by
  obtain ⟨ha,hb⟩ := sound e p u f c' h
  exact oldSafe e p u f _ ha hb

theorem whole_record_bound (B a d C K L c' : Nat)
    (hB : 1 ≤ B)
    (hsize : L ≤ B^(d+a+2))
    (hC : C ≤ B^C)
    (hRecord : c' ≤ C*L^K) :
    c' ≤ B^(K*(d+a+3)+C) := by
  have h1 : C*L^K ≤ B^C * (B^(d+a+2))^K :=
    Nat.mul_le_mul hC (Nat.pow_le_pow_left hsize K)
  have h2 : B^C * (B^(d+a+2))^K = B^(C+(d+a+2)*K) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
  have h3 : C+(d+a+2)*K ≤ K*(d+a+3)+C := by
    rw [Nat.mul_comm (d+a+2) K, Nat.add_comm C]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left K (by omega)) C
  calc
    c' ≤ C*L^K := hRecord
    _ ≤ B^C * (B^(d+a+2))^K := h1
    _ = B^(C+(d+a+2)*K) := h2
    _ ≤ B^(K*(d+a+3)+C) := Nat.pow_le_pow_right hB h3

#print axioms whole_record_bound
#print axioms wrapper_safe
#print axioms tagged_generator_safe
#print axioms fixed_code_fragment
#print axioms fixed_code_endpoint
#print axioms immediate_cap
end FixedChecker
