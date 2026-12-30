import Std
namespace Local
theorem checked_conflict {W C : Type} (Val : W → Prop) (Neg : C → Prop)
    (safe : ∀ w c, Neg c → ¬ Val w) (w : W) (c : C)
    (hw : Val w) (hc : Neg c) : False := safe w c hc hw

theorem generated_subhull {F C A : Type}
    (InF : F → Prop) (InC : C → Prop) (InA : A → Prop)
    (Tag : F → C → Prop) (p : A) (hp : InA p)
    (program : Nat → A → F → C)
    (closed : ∀ i a f, InA a → InF f → InC (program i a f))
    (localGen : ∀ f, InF f → ∃ i, Tag f (program i p f)) :
    ∀ f, InF f → ∃ c, InC c ∧ Tag f c := by
  intro f hf
  obtain ⟨i,hi⟩ := localGen f hf
  exact ⟨program i p f,closed i p f hp hf,hi⟩

theorem stage_enough (i t s : Nat) (hi : i ≤ s) (ht : t ≤ s) :
    max i t ≤ s := by omega

theorem internal_clock (b n k d a : Nat)
    (hbase : b ≤ (n+2)^a)
    (hdeg : a*k ≤ d) : b^k ≤ (n+2)^d := by
  have h1 := Nat.pow_le_pow_left hbase k
  rw [← Nat.pow_mul] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) hdeg)

theorem finite_seed_obstruction {F P C : Type} (Cert : F → C → Prop)
    (t : Nat → P → F → C) (legal : F → Prop)
    (D : Prop)
    (bridge : ∀ p, (∀ f, legal f → ∃ k, Cert f (t k p f)) → D)
    (negative : ¬ D) :
    ∀ p, ¬ (∀ f, legal f → ∃ k, Cert f (t k p f)) := by
  intro p h
  exact negative (bridge p h)

#print axioms checked_conflict
#print axioms generated_subhull
#print axioms stage_enough
#print axioms internal_clock
#print axioms finite_seed_obstruction
end Local
