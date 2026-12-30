import Lean
namespace ResourceFollowup.Trace

variable {C : Type}
def Valid (step : C → C) (initial : C) (run : Nat → C) (length : Nat) : Prop :=
  run 0 = initial ∧ ∀ i, i < length → run (i+1) = step (run i)

theorem prefix_unique (step : C → C) (initial : C) (r s : Nat → C) (nr ns : Nat)
    (hr : Valid step initial r nr) (hs : Valid step initial s ns) :
    ∀ k, k ≤ nr → k ≤ ns → r k = s k := by
  intro k
  induction k with
  | zero => intro _ _; exact hr.1.trans hs.1.symm
  | succ k ih =>
    intro hk1 hk2
    have eq := ih (by omega) (by omega)
    rw [hr.2 k (by omega), hs.2 k (by omega), eq]

theorem trap_persistent (step : C → C) (r : Nat → C) (n k : Nat)
    (hStep : ∀ i, i < n → r (i+1) = step (r i))
    (Trap : C → Prop) (hstable : ∀ c, Trap c → Trap (step c))
    (htrap : Trap (r k)) :
    ∀ t, k + t ≤ n → Trap (r (k+t)) := by
  intro t
  induction t with
  | zero => intro _; simpa using htrap
  | succ t ih =>
    intro ht
    have hprev : Trap (r (k+t)) := ih (by omega)
    have hlt : k+t<n := by omega
    rw [Nat.add_succ, hStep _ hlt]
    exact hstable _ hprev

/-- A verified finite nonhalting early entering a stable trap excludes every
represented terminating run of any length for the same deterministic machine.
This uses only induction within actual represented rows. -/
theorem trap_excludes_halt (step : C → C) (initial : C)
    (early : Nat → C) (K : Nat) (hp : Valid step initial early K)
    (Trap Halt : C → Prop)
    (hstable : ∀ c, Trap c → Trap (step c))
    (hdisjoint : ∀ c, Trap c → ¬Halt c)
    (hprefix : ∀ i, i ≤ K → ¬Halt (early i))
    (ht : Trap (early K)) :
    ∀ (run : Nat → C) (n : Nat), Valid step initial run n → ¬Halt (run n) := by
  intro run n hr
  by_cases hn : n ≤ K
  · have heq := prefix_unique step initial run early n K hr hp n (by omega) hn
    rw [heq]
    exact hprefix n hn
  · have hKn : K ≤ n := by omega
    have heq := prefix_unique step initial run early n K hr hp K hKn (by omega)
    have htrap : Trap (run K) := by rw [heq]; exact ht
    have hsum : K + (n-K) = n := by omega
    have ht2 := trap_persistent step run n K hr.2 Trap hstable htrap (n-K) (by omega)
    rw [hsum] at ht2
    exact hdisjoint _ ht2

/-- A represented finite run needs no infinite computation; padding only
fills coordinates outside the supplied rows with the initial configuration. -/
def padded (fallback : C) {n : Nat} (r : Fin (n+1) → C) (i : Nat) : C :=
  if h : i < n+1 then r ⟨i,h⟩ else fallback

def FiniteValid (step : C → C) (initial : C) {n : Nat} (r : Fin (n+1) → C) : Prop :=
  r ⟨0, Nat.zero_lt_succ n⟩ = initial ∧
  ∀ (i : Nat) (hi : i < n),
    r ⟨i+1, by omega⟩ = step (r ⟨i, by omega⟩)

theorem finite_to_valid (step : C → C) (initial : C) {n : Nat}
    (r : Fin (n+1) → C) (hr : FiniteValid step initial r) :
    Valid step initial (padded initial r) n := by
  refine ⟨?_, ?_⟩
  · simpa [padded] using hr.1
  · intro i hi
    have hi1 : i+1 < n+1 := by omega
    have hi0 : i < n+1 := by omega
    simpa [padded, hi0, hi1] using hr.2 i hi

theorem finite_trap_excludes_halt (step : C → C) (initial : C)
    {K : Nat} (early : Fin (K+1) → C) (hp : FiniteValid step initial early)
    (Trap Halt : C → Prop)
    (hstable : ∀ c, Trap c → Trap (step c))
    (hdisjoint : ∀ c, Trap c → ¬Halt c)
    (hnonhalt : ∀ i : Fin (K+1), ¬Halt (early i))
    (ht : Trap (early ⟨K, by omega⟩)) :
    ∀ (n : Nat) (run : Fin (n+1) → C), FiniteValid step initial run →
      ¬Halt (run ⟨n, by omega⟩) := by
  have h1 : ∀ i, i ≤ K → ¬Halt (padded initial early i) := by
    intro i hi
    have hil : i < K+1 := by omega
    simpa [padded, hil] using hnonhalt ⟨i,hil⟩
  have h2 : Trap (padded initial early K) := by
    simpa [padded] using ht
  intro n r hr
  have z := trap_excludes_halt step initial (padded initial early) K
    (finite_to_valid step initial early hp) Trap Halt hstable hdisjoint h1 h2
    (padded initial r) n (finite_to_valid step initial r hr)
  simpa [padded] using z

#print axioms finite_to_valid
#print axioms finite_trap_excludes_halt
#print axioms prefix_unique
#print axioms trap_persistent
#print axioms trap_excludes_halt
end ResourceFollowup.Trace
