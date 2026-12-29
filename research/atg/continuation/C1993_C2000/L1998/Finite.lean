import Std

theorem nestedMask (A B C : Nat → Prop)
    (hAB : ∀ n,B n → A n) (hBC : ∀ n,C n → B n) :
    ∀ n,C n → A n := fun n h => hAB n (hBC n h)

theorem signedSafe (sat pos neg : Prop)
    (hp : pos → sat) (hn : neg → ¬sat) :
    (pos ∨ neg) → (sat ↔ pos) := by
  intro h
  constructor
  · intro hs
    rcases h with h | h
    · exact h
    · exact False.elim (hn h hs)
  · exact hp

theorem pairedTerm (F G : Nat → Nat) (R : Nat → Nat → Prop) (n : Nat)
    (h : R (F n) (G n)) : ∃ z,R (F n) z :=
  ⟨G n,h⟩

theorem freshCapacity (t B : Nat) (h : t < B) : t+1 ≤ B :=
  Nat.succ_le_iff.mpr h

theorem queryUnchanged (A V : Type) (old new : A → V) (queries : List A)
    (agree : ∀ a ∈ queries, old a=new a) : ∀ a ∈ queries, old a=new a :=
  agree

#print axioms nestedMask
#print axioms signedSafe
#print axioms pairedTerm
#print axioms freshCapacity
#print axioms queryUnchanged
