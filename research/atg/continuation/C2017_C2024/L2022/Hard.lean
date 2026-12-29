import Std

theorem clippedTimeout (B T t : Nat) (ht : t≤T) (h : min B T<t) : B<t := by
  by_cases hB : B≤T
  · simpa [Nat.min_eq_left hB] using h
  · have hT : T≤B := Nat.le_of_not_ge hB
    have x : T<t := by simpa [Nat.min_eq_right hT] using h
    exact False.elim (Nat.not_lt_of_ge ht x)

theorem clockBound (raw N d : Nat) (h : raw≤N) :
    (raw+2)^d≤(N+2)^d :=
  Nat.pow_le_pow_left (Nat.add_le_add_right h 2) d

theorem shellFit (m a N raw : Nat)
    (hm : m^a≤N) (hr : raw≤m^a) : raw≤N :=
  Nat.le_trans hr hm

theorem timeoutNecessary (failure timeout : Prop)
    (h : ¬timeout → ¬failure) (hf : failure) : ¬¬timeout := by
  intro hn
  exact h hn hf

theorem prefixChoice (parent z o : Prop)
    (hp : parent) (hsp : parent → z∨o) (hn : ¬z) : o := by
  rcases hsp hp with h|h
  · exact False.elim (hn h)
  · exact h

#print axioms clippedTimeout
#print axioms clockBound
#print axioms shellFit
#print axioms timeoutNecessary
#print axioms prefixChoice
