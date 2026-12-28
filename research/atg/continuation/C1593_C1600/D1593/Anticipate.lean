import Std
namespace ATG.PaperII.Anticipate1593
/-- No consistency of speculative full histories is necessary for sound
candidate acceptance: exact raw Val is recomputed. -/
theorem candidate_sound {F W : Type} (Val : F → W → Prop)
    (f g : F) (w : W) (same : g=f) (valid : Val g w) : Val f w :=
  same ▸ valid

/-- A correct actual read transcript carries a candidate in the searched
support; its genuine witness cannot coexist with rejected first key. -/
theorem no_delayed {W : Type} (Val Searched : W → Prop)
    (reject : ∀ w, Searched w → ¬Val w)
    (actual : W) (found : Searched actual) (valid : Val actual) : False :=
  reject actual found valid

/-- If two traces produce the same bits at the chosen adaptive read address,
the transition and output from that deterministic state coincide. -/
theorem same_step {S Addr : Type} (next : S → Bool → S)
    (s : S) (addr : S → Addr) (a b : Addr → Bool)
    (agree : a (addr s) = b (addr s)) :
    next s (a (addr s)) = next s (b (addr s)) := by rw [agree]

theorem branch_bound (b : Nat) : 2^(b+1)=2*2^b := by
  rw [Nat.pow_succ,Nat.mul_comm]

#print axioms candidate_sound
#print axioms no_delayed
#print axioms same_step
end ATG.PaperII.Anticipate1593
