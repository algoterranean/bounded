import Std
namespace Z1738

/-- A checked proof either obtains the forbidden witness or yields strictly smaller request. -/
theorem one_chain {C : Type} (size : C → Nat) (J : Prop) (Good : C → Prop)
    (step : ∀ c, Good c → J ∨ ∃ d, Good d ∧ size d < size c)
    (c : C) (hc : Good c) : J := by
  have h : ∀ n, ∀ x : C, size x = n → Good x → J := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x he hx
      rcases step x hx with hJ | ⟨d,hd,lt⟩
      · exact hJ
      · exact ih (size d) (by simpa only [he] using lt) d rfl hd
  exact h (size c) c rfl hc

theorem width_guard (actual declared outer : Nat)
    (ha : actual ≤ declared) (hd : declared < outer) : actual < outer :=
  Nat.lt_of_le_of_lt ha hd

theorem chain_step (current spent initial next : Nat)
    (h : current+spent≤initial) (hnext : next < current) :
    next+(spent+1)≤initial := by omega

/-- Bounded decode cannot by itself supply a budget witness. -/
theorem decode_with_fuel {R B C : Type} (rank : R → Nat) (len : B → Nat)
    (Valid : R → Prop) (Check : R → C → Prop) (decode : R → B → C)
    (guard : ∀ r b, Valid r → rank r ≤ len b → Check r (decode r b))
    (r : R) (hr : Valid r) (fuel : ∃ b, rank r≤len b) :
    ∃ c, Check r c := by
  obtain ⟨b,hb⟩ := fuel
  exact ⟨decode r b,guard r b hr hb⟩

#print axioms one_chain
#print axioms width_guard
#print axioms chain_step
#print axioms decode_with_fuel
end Z1738
