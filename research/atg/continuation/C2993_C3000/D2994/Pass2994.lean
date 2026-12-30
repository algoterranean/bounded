import Std
namespace ATG.Pass2994

-- Semantic core for a deterministic, first timely terminal, whose
-- separately supplied YES witness and submitted NO challenge differ.
def Pass (time cap : Nat) (yes : Bool) (V : W → Prop) (w : W) : Prop :=
  time ≤ cap ∧ ((yes=true ∧ ∃ a, V a) ∨ (yes=false ∧ ¬V w))

theorem timely_valid_sign (t c : Nat) (h : t≤c) (s : Bool)
    (V : W → Prop) (w : W) (hw : V w) :
    Pass t c s V w ↔ s=true := by
  constructor
  · rintro ⟨_,hs|hn⟩
    · exact hs.1
    · exact False.elim (hn.2 hw)
  · intro hs
    exact ⟨h,Or.inl ⟨hs,w,hw⟩⟩

theorem timeout_fails (t c : Nat) (h : c<t) (s : Bool)
    (V : W → Prop) (w : W) : ¬Pass t c s V w :=
  fun hh => Nat.not_le_of_gt h hh.1

theorem negative_dummy_timely (t c : Nat) (V : W → Prop)
    (w : W) (h : ¬V w) :
    Pass t c false V w ↔ t≤c := by
  constructor
  · exact fun hh => hh.1
  · exact fun ht => ⟨ht,Or.inr ⟨rfl,h⟩⟩

theorem unary_cap_min (n d : Nat) : 2^d ≤ (n+2)^d :=
  Nat.pow_le_pow_left (by omega) d

#print axioms timely_valid_sign
#print axioms timeout_fails
#print axioms negative_dummy_timely
#print axioms unary_cap_min
end ATG.Pass2994
