import Std
namespace Collection2791

/-- A cofinal sequence of delays is incompatible with any single retained
size bound, when elapsed time is paid in physical record length. This is
an abstract kernel; the ultrapower and cryptographic adversary are external. -/
theorem no_trace_collection {X T : Type} (Small : X → Prop) (Good : X → T → Prop)
    (elapsed size : T → Nat) (bound : Nat → Nat)
    (physical : ∀ t, elapsed t ≤ size t)
    (delays : ∀ k, ∃ x, Small x ∧ ∀ t, Good x t → bound k < elapsed t)
    (cofinal : ∀ s, ∃ k, s ≤ bound k) :
    ¬ ∃ s, ∀ x, Small x → ∃ t, Good x t ∧ size t ≤ s := by
  rintro ⟨s, h⟩
  obtain ⟨k,hk⟩ := cofinal s
  obtain ⟨x,hx,hd⟩ := delays k
  obtain ⟨t,ht,hs⟩ := h x hx
  exact (Nat.not_lt_of_ge (Nat.le_trans (physical t) (Nat.le_trans hs hk))) (hd t ht)

/-- Retained bound in polynomial hull, with a cutoff depending on the bound,
not on the chosen hard source. -/
theorem physical_bound_fails (m k s elapsed size : Nat)
    (hs : s ≤ m^k) (hp : elapsed ≤ size) (hd : m^k < elapsed) : s < size := by omega

/-- A real timely wrong verdict cannot later become the correct first halt. -/
theorem correct_total_forces_timeout {T : Type} (terminal : T → Prop)
    (time : T → Nat) (verdict : T → Bool) (cap : Nat) (want : Bool)
    (failure : ∀ t, terminal t → time t ≤ cap → verdict t ≠ want)
    (t : T) (ht : terminal t) (hv : verdict t=want) : cap < time t := by
  exact Nat.lt_of_not_ge (fun h => failure t ht h hv)

/-- A timely wrong first history contradicts any correct first history. -/
theorem wrong_first_impossible {T : Type} (terminal : T → Prop) (verdict : T → Bool)
    (unique : ∀ t u, terminal t → terminal u → t=u) (t u : T)
    (ht : terminal t) (hu : terminal u) (h : verdict t ≠ verdict u) : False := by
  exact h (congrArg verdict (unique t u ht hu))

#print axioms wrong_first_impossible
#print axioms no_trace_collection
#print axioms physical_bound_fails
#print axioms correct_total_forces_timeout
end Collection2791
