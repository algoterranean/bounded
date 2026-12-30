import Std

theorem maskTrans (A B C : Nat → Prop)
    (hAB : ∀ i,B i → A i) (hBC : ∀ i,C i → B i) :
    ∀ i,C i → A i := fun i h => hAB i (hBC i h)

theorem paddedTransfer (f : Nat → Nat) (S : Nat → Prop)
    (good : Nat → Prop) (n : Nat) (hs : S n) (hg : good (f n)) :
    ∃ x,S x ∧ good (f x) := ⟨n,hs,hg⟩

theorem thinTransfer (P S T : Nat → Prop)
    (thin : ∀ n,T n → S n)
    (hom : ∀ n,T n → P n)
    (h : ∃ n,T n) : ∃ n,S n ∧ P n := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,thin n hn,hom n hn⟩

theorem taggedSafe (sat pos neg : Prop)
    (hp : pos → sat) (hn : neg → ¬sat) :
    (pos ∨ neg) → (sat ↔ pos) := by
  intro H
  constructor
  · intro hs
    rcases H with h|h
    · exact h
    · exact False.elim (hn h hs)
  · exact hp

theorem clockDomination (elapsed d base : Nat)
    (h : elapsed≤2^d) (hb : 2≤base) : elapsed≤base^d :=
  Nat.le_trans h (Nat.pow_le_pow_left hb d)

#print axioms maskTrans
#print axioms paddedTransfer
#print axioms thinTransfer
#print axioms taggedSafe
#print axioms clockDomination
