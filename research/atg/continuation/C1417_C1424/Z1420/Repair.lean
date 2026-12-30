import Init
namespace Z1420

def P (yes valid supplied : Bool) : Prop := if yes then supplied = true else valid = false

def firstYes (A submitted cached : Bool) : Bool := !A && (submitted || cached)

theorem freshness (A submitted cached upgraded : Bool)
    (safe : A = true → upgraded = false)
    (h : firstYes A submitted cached = false) (hu : upgraded = true) :
    A = false ∧ submitted = false ∧ cached = false := by
  cases A <;> cases submitted <;> cases cached <;> cases upgraded <;>
    simp_all [firstYes]

theorem forced_first (A submitted cached : Bool)
    (safe : A = true → submitted = false) :
    P (firstYes A submitted cached) submitted (firstYes A submitted cached) := by
  cases A <;> cases submitted <;> cases cached <;> simp_all [firstYes,P]

theorem cached_no_upgrade (A submitted candidate : Bool)
    (safe : A = true → candidate = false) (hv : candidate = true) :
    firstYes A submitted true = true := by
  cases A <;> cases submitted <;> cases candidate <;> simp_all [firstYes]

theorem safe_negative (candidate : Bool) (h : candidate = false) : P false candidate false := by
  simp [P,h]

theorem reuse (yes candidate : Bool)
    (h : ¬ (yes = false ∧ candidate = true)) : P yes candidate yes := by
  cases yes <;> cases candidate <;> simp_all [P]

theorem append_class (old : List Nat) (new : Nat) :
    new ∈ new :: old ∧ ∀ x, x ∈ old → x ∈ new :: old := by
  simp only [List.mem_cons, true_or, true_and]
  exact fun x h => Or.inr h

#print axioms freshness
#print axioms forced_first
#print axioms cached_no_upgrade
#print axioms safe_negative
#print axioms reuse
#print axioms append_class
end Z1420
