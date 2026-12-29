import Std
namespace A1772

-- Width primary; ordinary=0, special=1.
def rank (width : Nat) (special : Bool) : Nat :=
  2*width + (if special then 1 else 0)

theorem ordinary_to_any (w w' : Nat) (s : Bool) (h : w' < w) :
    rank w' s < rank w false := by
  cases s <;> simp [rank] <;> omega

theorem extra_to_ordinary (w w' : Nat) (h : w' ≤ w) :
    rank w' false < rank w true := by
  simp [rank]
  omega

theorem same_width_extra_priority (width i j M : Nat)
    (hi : i < M) (hj : j < i) :
    (M+1)*width+j < (M+1)*width+i := by omega

theorem bounded_readout_negative
    {W T S : Type}
    (EVal : W → Prop) (Tok : T → S → Prop) (Cap : T → Prop)
    (projT : W → T) (projS : W → S)
    (project : ∀ w, EVal w → Cap (projT w) ∧ Tok (projT w) (projS w))
    (safe : ∀ t s, Cap t → Tok t s → False) :
    ∀ w, ¬ EVal w := by
  intro w hw
  obtain ⟨hc,ht⟩ := project w hw
  exact safe _ _ hc ht

theorem collection_fails {F W C : Type}
    (E : F) (Window : F → Prop) (Val : F → W → Prop)
    (Bounded : F → C → Prop)
    (hE : Window E)
    (hNeg : ∀ w, ¬ Val E w) (hNo : ∀ c, ¬ Bounded E c) :
    ¬ (∀ f, Window f → (∃ w, Val f w) ∨ ∃ c, Bounded f c) := by
  intro h
  cases h E hE with
  | inl hw =>
      obtain ⟨w,hv⟩ := hw
      exact hNeg w hv
  | inr hc =>
      obtain ⟨c,hb⟩ := hc
      exact hNo c hb

theorem irrelevant_arg_defeats_all_bound (L W : Nat) (h : W < L) :
    ¬ L ≤ W := by omega

end A1772
