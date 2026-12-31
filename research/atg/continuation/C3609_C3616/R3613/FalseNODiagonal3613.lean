import Std
namespace R3613

/-- The semantic part of the clocked self-query wrapper. `returned`
models the result of a completed refuter computation. -/
def choose (val : α → β → Bool) [DecidableEq α]
    (input : α) (returned : Option (α × β)) : Bool :=
  match returned with
  | none => false
  | some (f,w) => if f = input then val input w else false

theorem choose_sound [DecidableEq α] {val : α → β → Bool}
    {input : α} {returned : Option (α × β)}
    (h : choose val input returned = true) :
    ∃ w, val input w = true := by
  cases returned with
  | none => simp [choose] at h
  | some r =>
    rcases r with ⟨f,w⟩
    by_cases he : f=input
    · exact ⟨w, by simpa [choose,he] using h⟩
    · simp [choose,he] at h

theorem self_reply [DecidableEq α] {val : α → β → Bool} {f : α} {w : β}
    (h : val f w = true) : choose val f (some (f,w)) = true := by
  simp [choose,h]

def cutoff (cap time : Nat) (r : α × β) : Option (α × β) :=
  if time≤cap then some r else none

theorem false_no_needs_late [DecidableEq α] {val : α → β → Bool}
    {f : α} {w : β} {cap time : Nat}
    (hv : val f w = true)
    (hn : choose val f (cutoff cap time (f,w)) = false) : cap < time := by
  apply Nat.lt_of_not_ge
  intro ht
  simp [cutoff,ht,choose,hv] at hn

theorem budget_power (n k C d : Nat) (h : k*C≤d) :
    ((n+2)^k)^C ≤ (n+2)^d := by
  rw [←Nat.pow_mul]
  exact Nat.pow_le_pow_right (by omega) h

theorem minimum_time (n k time : Nat) (h : (n+2)^k<time) :
    2^k<time :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) h

end R3613
#print axioms R3613.choose_sound
#print axioms R3613.self_reply
#print axioms R3613.false_no_needs_late
#print axioms R3613.budget_power
#print axioms R3613.minimum_time
