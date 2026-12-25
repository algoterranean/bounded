import Std

namespace TrackA.Clocks

def capped (b k B : Nat) := min (B+1) (b^k)

theorem lowerCap (b k B D : Nat) (le : D ≤ B) :
    capped b k D = min (D+1) (capped b k B) := by
  unfold capped
  omega

theorem exact (b k B : Nat) : capped b k B = B ↔ b^k = B := by
  unfold capped
  omega

theorem interval (b k B : Nat) : B ≤ capped b k B ↔ B ≤ b^k := by
  unfold capped
  omega

-- The generic prefix/full distinction at one input.
theorem present {W : Type} (size : W → Nat) (hit : W → Prop) (limit : Nat)
    (clock : ∃ c, size c = limit)
    (freeze : ∀ x y, size x ≤ size y → hit x → hit y) :
    (∃ x, size x ≤ limit ∧ hit x) ↔ ∃ x, size x = limit ∧ hit x := by
  constructor
  · rintro ⟨x, hx, ok⟩
    obtain ⟨c, hc⟩ := clock
    exact ⟨c, hc, freeze x c (by omega) ok⟩
  · rintro ⟨x, hx, ok⟩
    exact ⟨x, by omega, ok⟩

theorem missing {W : Type} (size : W → Nat) (hit : W → Prop) (limit : Nat)
    (small : ∀ c, size c < limit)
    (early : ∃ c, hit c) :
    (¬ ∃ c, size c = limit ∧ hit c) ∧ ∃ c, size c ≤ limit ∧ hit c := by
  obtain ⟨a, ok⟩ := early
  refine ⟨?_, a, Nat.le_of_lt (small a), ok⟩
  rintro ⟨c, hc, _⟩
  exact (Nat.ne_of_lt (small c)) hc

-- Structural invariant behind the local consistency check for decision.
inductive Formula where
  | leaf (b : Bool)
  | fork (a b : Formula)

def sat : Formula → Bool
  | .leaf b => b
  | .fork a b => sat a || sat b

theorem decide (p : Formula → Bool)
    (base : ∀ b, p (.leaf b) = b)
    (step : ∀ a b, p (.fork a b) = (p a || p b)) :
    ∀ f, p f = sat f := by
  intro f
  induction f with
  | leaf b => exact base b
  | fork a b ia ib => simp only [step, ia, ib, sat]

#print axioms lowerCap
#print axioms exact
#print axioms interval
#print axioms present
#print axioms missing
#print axioms decide
end TrackA.Clocks
