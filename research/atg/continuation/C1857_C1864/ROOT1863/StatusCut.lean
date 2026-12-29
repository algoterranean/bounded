import Std
namespace StatusCut

/-- All actual equalities on a finite represented chain imply endpoint equality,
    when the vector itself is represented. -/
theorem adjacent_endpoint {α : Type} (v : Nat → α) (n : Nat)
    (h : ∀ i, i < n → v i = v (i+1)) : v 0 = v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n)))).trans (h n (Nat.lt_succ_self n))

/-- The first-transition search can always find an actual edge if endpoints differ. -/
theorem transition_exists {α : Type} [DecidableEq α] (v : Nat → α) (n : Nat)
    (h : v 0 ≠ v n) : ∃ i, i < n ∧ v i ≠ v (i+1) := by
  induction n with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    by_cases hn : v n = v (n+1)
    · obtain ⟨i,hi,hne⟩ := ih (fun h0 => h (h0.trans hn))
      exact ⟨i,Nat.lt_trans hi (Nat.lt_succ_self n),hne⟩
    · exact ⟨n,Nat.lt_succ_self n,hn⟩

/-- A represented exact status vector cannot fit local adjacent equivalences
    and opposite endpoints. This operates on actual finite represented objects. -/
theorem no_status_vector (status : Nat → Prop) (v : Nat → Bool) (n : Nat)
    (left : ¬ status 0) (right : status n)
    (adj : ∀ i, i < n → (status i ↔ status (i+1)))
    (exactness : ∀ i, i ≤ n → (v i = true ↔ status i)) : False := by
  have heq : v 0 = v n := adjacent_endpoint v n (fun i hi => by
    have e1 := exactness i (Nat.le_of_lt hi)
    have e2 := exactness (i+1) (Nat.succ_le_of_lt hi)
    have ht : v i = true ↔ v (i+1) = true := e1.trans ((adj i hi).trans e2.symm)
    cases h1 : v i <;> cases h2 : v (i+1) <;> simp_all)
  exact left ((exactness 0 (Nat.zero_le n)).mp (heq.trans ((exactness n (Nat.le_refl n)).mpr right)))

/-- A genuine signed pack would project to a status vector by local soundness. -/
theorem no_signed_pack (status : Nat → Prop) (n : Nat) (left : ¬ status 0)
    (right : status n) (adj : ∀ i, i < n → (status i ↔ status (i+1)))
    (Pack : Type) (bits : Pack → Nat → Bool)
    (positive : ∀ p i, i ≤ n → bits p i = true → status i)
    (negative : ∀ p i, i ≤ n → bits p i = false → ¬ status i) : Pack → False := by
  intro p
  apply no_status_vector status (bits p) n left right adj
  intro i hi
  constructor
  · exact positive p i hi
  · intro hs
    cases h : bits p i with
    | true => rfl
    | false => exact False.elim (negative p i hi h hs)

#print axioms adjacent_endpoint
#print axioms transition_exists
#print axioms no_status_vector
#print axioms no_signed_pack
end StatusCut
