import Std

namespace TrackA.Advice

-- One existential step, assuming the compiler and perfect solver interfaces.
theorem compileExists {Z U F A : Type}
    (Q : Z → U → Prop) (V : F → A → Prop)
    (f : Z → F) (enc : Z → U → A) (dec : Z → A → U)
    (out : F → A) (accept : F → Prop)
    (forward : ∀ z u, Q z u → V (f z) (enc z u))
    (backward : ∀ z a, V (f z) a → Q z (dec z a))
    (perfect : ∀ w a, V w a → accept w)
    (sound : ∀ w, accept w → V w (out w))
    (z : Z) : ((∃ u, Q z u) ↔ accept (f z)) ∧
        (accept (f z) → Q z (dec z (out (f z)))) := by
  have witness := fun h => backward z _ (sound (f z) h)
  refine ⟨⟨?_, fun h => ⟨_, witness h⟩⟩, witness⟩
  rintro ⟨u, h⟩
  exact perfect _ _ (forward z u h)

-- Positive proof comparison at the level of a class of models.
theorem unchanged {M : Type} (base stronger goal : M → Prop)
    (incl : ∀ m, stronger m → base m)
    (upgrade : ∀ m, base m → ¬goal m → stronger m) :
    (∀ m, base m → goal m) ↔ (∀ m, stronger m → goal m) := by
  constructor
  · exact fun h m hm => h m (incl m hm)
  · intro h m hm
    exact Classical.byContradiction fun hn => hn (h m (upgrade m hm hn))

theorem runs (blocks : Nat → Nat) (q : Nat)
    (one : blocks 0 = 1) (split : ∀ i, blocks (i+1) ≤ blocks i * (q+1)) (r : Nat) :
    blocks r ≤ (q+1)^r := by
  induction r with
  | zero => simp [one]
  | succ r ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans (split r) (Nat.mul_le_mul_right _ ih)

-- Simulate a finite binary decision tree with one hidden positive address.
inductive Query where
  | guess (a : Nat)
  | ask (a : Nat) (no yes : Query)

def output (x : Nat) : Query → Nat
  | .guess a => a
  | .ask a no yes => if x = a then output x yes else output x no

def erased : Query → List Nat
  | .guess a => [a]
  | .ask a no _ => a :: erased no

theorem firstChange (x : Nat) (t : Query) (h : output x t = x) : x ∈ erased t := by
  induction t with
  | guess a => simp [output] at h; simp [erased, h]
  | ask a no yes ih _ =>
    by_cases e : x = a
    · simp [erased, e]
    · simp [output, e] at h
      exact List.mem_cons.mpr (Or.inr (ih h))

#print axioms compileExists
#print axioms unchanged
#print axioms runs
#print axioms firstChange
end TrackA.Advice
