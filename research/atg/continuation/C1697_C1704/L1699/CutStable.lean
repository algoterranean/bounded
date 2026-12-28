import Std
namespace L1699
-- Separate bounded witnesses, genuine checker, and the preserved sort.
theorem retained_certificate {W : Type} (C I : W → Prop) (len : W → Nat)
    (B : Nat) (bound : ∃ c, C c ∧ len c ≤ B)
    (closed : ∀ c, len c ≤ B → I c) : ∃ c, C c ∧ I c := by
  obtain ⟨c,hc,hb⟩ := bound
  exact ⟨c,hc,closed c hb⟩
theorem omitted_certificate {W : Type} (C I : W → Prop) (len : W → Nat)
    (B : Nat → Nat) (cut : ∀ c, I c → ∃ k, len c ≤ B k)
    (excludes : ∀ k c, len c ≤ B k → ¬ C c) : ¬ ∃ c, C c ∧ I c := by
  rintro ⟨c,hc,hi⟩
  obtain ⟨k,hk⟩ := cut c hi
  exact excludes k c hk hc
theorem pad_complete {W P : Type} (C : W → Prop) (Pad : P → Prop)
    (a : ∃ c, C c) (b : ∃ p, Pad p) : ∃ z : W × P, C z.1 ∧ Pad z.2 := by
  obtain ⟨c,hc⟩ := a
  obtain ⟨p,hp⟩ := b
  exact ⟨(c,p),hc,hp⟩
theorem pad_not_short {W : Type} (C : W → Prop) (len : W → Nat)
    (b B : Nat) (lo : ∀ z, C z → b ≤ len z) (hi : B < b) :
    ¬ ∃ z, C z ∧ len z ≤ B := by
  rintro ⟨z,hc,hz⟩
  have h := lo z hc
  exact Nat.not_lt_of_ge (Nat.le_trans h hz) hi
#print axioms retained_certificate
#print axioms omitted_certificate
#print axioms pad_complete
#print axioms pad_not_short
end L1699
