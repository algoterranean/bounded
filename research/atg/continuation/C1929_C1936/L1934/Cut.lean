import Std
namespace L1934

/-- Initial closure supplies all ambient bounded witnesses, not merely
    those chosen by a particular oracle selector. -/
theorem bounded_exists_agree {C A : Type} (emb : C → A)
    (Bnd : A → Prop) (Pred : A → Prop)
    (initial : ∀ x, Bnd x → ∃ y, emb y = x) :
    (∃ x, Bnd x ∧ Pred x) ↔ (∃ y, Bnd (emb y) ∧ Pred (emb y)) := by
  constructor
  · rintro ⟨x,hb,hp⟩
    obtain ⟨y,he⟩ := initial x hb
    exact ⟨y,he ▸ hb,he ▸ hp⟩
  · rintro ⟨y,hb,hp⟩
    exact ⟨emb y,hb,hp⟩

/-- The finite ambient worst-case shortest-record witness gives one bound
    for every input at the same scale. -/
theorem maximum_minimum {F C : Type} (Req : F → Prop)
    (Record : F → C → Prop) (len : C → Nat)
    (worst : F) (cw : C) (hw : Record worst cw)
    (maximal : ∀ f, Req f → ∀ c, Record worst c →
      ∃ d, Record f d ∧ len d ≤ len c)
    (cap : Nat) (hi : len cw ≤ cap) :
    ∀ f, Req f → ∃ d, Record f d ∧ len d ≤ cap := by
  intro f hf
  rcases maximal f hf cw hw with ⟨d,hd,hl⟩
  exact ⟨d,hd,Nat.le_trans hl hi⟩

theorem cut_safe {F W C : Type} (Val : F → W → Prop)
    (Rec : F → C → Prop) (inF : F → Prop) (inW : W → Prop) (inC : C → Prop)
    (safe : ∀ f w c, inF f → inW w → inC c → Rec f c → ¬ Val f w) :
    ∀ f w c, inF f → inW w → inC c → Rec f c → ¬ Val f w := safe

/-- Prefix-maximum bound on a power window gives the required external
    certificate exponent j(k)=d*k. -/
theorem window_bound (n k K d : Nat) (hk : k ≤ K) (hk1 : 1 ≤ k)
    (hn : 1 ≤ n) (s : Nat → Nat)
    (window : ∀ m, n ≤ m → m ≤ n^K → s m ≤ m^d) :
    s (n^k) ≤ n^(k*d) := by
  have hlow : n ≤ n^k := by
    simpa using Nat.pow_le_pow_right hn hk1
  have hhigh : n^k ≤ n^K := Nat.pow_le_pow_right hn hk
  simpa [Nat.pow_mul] using window (n^k) hlow hhigh

#print axioms bounded_exists_agree
#print axioms maximum_minimum
#print axioms cut_safe
#print axioms window_bound
end L1934
