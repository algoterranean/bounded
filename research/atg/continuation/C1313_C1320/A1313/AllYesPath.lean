import Std
namespace A1313

def trace {S K : Type} (query : S → K) (step : S → Bool → S)
    (answer : K → Bool) : Nat → S → List K
  | 0, _ => []
  | n+1, s => query s :: trace query step answer n (step s (answer (query s)))

theorem all_yes_path {S K : Type} [DecidableEq K]
    (query : S → K) (step : S → Bool → S) (hidden : K)
    (n : Nat) (s : S)
    (h : hidden ∉ trace query step (fun _ => true) n s) :
    trace query step (fun k => if k=hidden then false else true) n s =
      trace query step (fun _ => true) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [trace, List.mem_cons, not_or] at h
    have hne : query s ≠ hidden := by
      intro he
      exact h.1 he.symm
    simp only [trace, if_neg hne]
    rw [ih (step s true) h.2]

theorem hidden_hit_in_yes_path {S K : Type} [DecidableEq K]
    (query : S → K) (step : S → Bool → S) (hidden : K)
    (n : Nat) (s : S)
    (h : hidden ∈ trace query step (fun k => if k=hidden then false else true) n s) :
    hidden ∈ trace query step (fun _ => true) n s := by
  by_cases hh : hidden ∈ trace query step (fun _ => true) n s
  · exact hh
  · rw [all_yes_path query step hidden n s hh] at h
    exact False.elim (hh h)

#print axioms all_yes_path
#print axioms hidden_hit_in_yes_path
end A1313
