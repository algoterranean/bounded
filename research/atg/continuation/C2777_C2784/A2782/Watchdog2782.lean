import PaperII
namespace ATG.PaperII.Watchdog2782

def bad (n : Nat) : CNF := [[⟨n,true⟩],[⟨n,false⟩]]

theorem bad_false (n : Nat) (w : Word) :
    (bad n).all (fun c => c.any (litTrue w)) = false := by
  cases h : w[n]? with
  | none => simp [bad,litTrue,h]
  | some b => cases b <;> simp [bad,litTrue,h]

theorem bad_length (n : Nat) : n ≤ (encodeCNF (bad n)).length := by
  simp [bad, encodeCNF, encodeClause, encodeLiteral, tokenOpen, tokenClose,
    tokenPos, tokenNeg, tokenStroke, tokenEnd]
  omega

/-- A capped alarm's numerical value. No existence of a physical word this long is assumed. -/
def alarm (n d : Nat) : Nat := (n+2)^d

theorem alarm_mono (n m d : Nat) (h:n≤m) : alarm n d ≤ alarm m d := by
  unfold alarm
  exact Nat.pow_le_pow_left (by omega) _

/-- An honest timer can reject only after its entire tick budget. -/
theorem first_no_paid (budget t width : Nat)
    (rejectAt : t = budget) (tracePaid : t+1≤width) :
    budget < width := by omega

/-- Exact recurrence for the actual capped-clock rows (at positive elapsed). -/
def capIter (n t : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => min t ((n+2)*capIter n t d)

theorem cap_exact (n t d : Nat) (ht : 1≤t) :
    capIter n t d = min t (alarm n d) := by
  induction d with
  | zero => simp [capIter,alarm,Nat.min_eq_right ht]
  | succ d ih =>
    rw [capIter,ih]
    unfold alarm
    rw [Nat.pow_succ, Nat.mul_comm ((n+2)^d)]
    by_cases h : t ≤ (n+2)^d
    · rw [Nat.min_eq_left h]
      have h1 : t≤(n+2)*t := by
        calc
          t = 1*t := (Nat.one_mul t).symm
          _ ≤ (n+2)*t := Nat.mul_le_mul_right t (by omega)
      have h2 : t≤(n+2)*(n+2)^d :=
        Nat.le_trans h1 (Nat.mul_le_mul_left _ h)
      rw [Nat.min_eq_left h1,Nat.min_eq_left h2]
    · rw [Nat.min_eq_right (by omega : (n+2)^d ≤ t)]

theorem cap_accept_iff (n t d : Nat) (ht:1≤t) :
    capIter n t d = t ↔ t≤alarm n d := by
  rw [cap_exact n t d ht]
  constructor
  · intro h
    exact h ▸ Nat.min_le_right _ _
  · exact Nat.min_eq_left

/-- Physical one-hot record width from the historical capped-clock format. -/
def clockWidth (d t : Nat) : Nat := (d+1)*(t+1)+1

theorem clock_tick_paid (d t : Nat) : t+1 ≤ clockWidth d t := by
  unfold clockWidth
  rw [Nat.add_mul]
  omega

theorem negative_alarm_forces_growth (old : Nat → Prop)
    (down : ∀ x y, x≤y → old y → old x)
    (n d t width : Nat)
    (hbad : n≤ (encodeCNF (bad n)).length)
    (hreject : alarm (encodeCNF (bad n)).length d ≤ t)
    (htrace : t+1≤width) (hwidth: old width) :
    old (alarm n d) := by
  apply down _ width _ hwidth
  have hm := alarm_mono n (encodeCNF (bad n)).length d hbad
  omega

/-- A search history need only certify a positive formula.
In particular, no negative-terminal clause follows for the same machine. -/
theorem positive_only_example :
    ∃ sat yes no : Bool → Bool,
      (∀ f, sat f=true → yes f=true) ∧
      (∀ f, yes f=true → sat f=true) ∧
      (∃ f, sat f=false ∧ no f=false) := by
  refine ⟨id,id,fun _=>false,?_,?_,false,rfl,rfl⟩ <;> intro f h <;> exact h

#print axioms bad_false
#print axioms bad_length
#print axioms alarm_mono
#print axioms first_no_paid
#print axioms cap_exact
#print axioms cap_accept_iff
#print axioms clock_tick_paid
#print axioms negative_alarm_forces_growth
#print axioms positive_only_example
end ATG.PaperII.Watchdog2782
