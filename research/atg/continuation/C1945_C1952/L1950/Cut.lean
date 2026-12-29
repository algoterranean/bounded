import Std

theorem worstBound (minLen : Nat → Nat) (N w B : Nat)
    (hw : ∀ i, i < N → minLen i ≤ minLen w)
    (hb : minLen w ≤ B) : ∀ i, i < N → minLen i ≤ B :=
  fun i hi => Nat.le_trans (hw i hi) hb

theorem terminalCorrect (sat dummy real : Bool)
    (hd : dummy = real)
    (hyes : dummy = true → sat = true)
    (hno : sat = true → real = true) : dummy = sat := by
  cases sat <;> cases dummy <;> simp_all

theorem choosePrefix (parent child0 child1 decision : Prop)
    (hpar : parent)
    (hsplit : parent → child0 ∨ child1)
    (hdec : decision ↔ child0) :
    (decision → child0) ∧ (¬decision → child1) := by
  constructor
  · exact hdec.mp
  · intro hn
    rcases hsplit hpar with h | h
    · exact False.elim (hn (hdec.mpr h))
    · exact h

theorem shellPadding (m n q rawLen : Nat) (h : rawLen ≤ m^q)
    (hshell : m^q ≤ n ∧ n < (m+1)^q) : rawLen ≤ n :=
  Nat.le_trans h hshell.left

#print axioms worstBound
#print axioms terminalCorrect
#print axioms choosePrefix
#print axioms shellPadding
