import Std

namespace R2745

/-- Actual finite hash-filtered seed witnesses. The hashes are supplied data,
    and no promise that every query has exactly one witness is made. -/
def survives {Seed Out TagH TagG : Type} [DecidableEq TagH] [DecidableEq TagG]
    (f : Seed → Out) (h : Out → TagH) (g : Seed → TagG) (z : TagH) (zero : TagG)
    (r : Seed) : Bool := decide (h (f r) = z ∧ g r = zero)

theorem survives_iff {Seed Out TagH TagG : Type} [DecidableEq TagH] [DecidableEq TagG]
    (f : Seed → Out) (h : Out → TagH) (g : Seed → TagG) (z : TagH) (zero : TagG)
    (r : Seed) : survives f h g z zero r = true ↔ h (f r) = z ∧ g r = zero := by
  simp [survives]

def bitPred {S I : Type} (legal : S → Bool) (bit : S → I → Bool) (i : I) : Prop :=
  ∃ s, legal s = true ∧ bit s i = true

theorem unique_bits {S I : Type} (legal : S → Bool) (bit : S → I → Bool)
    (r : S) (hr : legal r = true) (hu : ∀ s, legal s = true → s = r) :
    ∀ i, bitPred legal bit i ↔ bit r i = true := by
  intro i
  constructor
  · rintro ⟨s, hs, hb⟩
    simpa [hu s hs] using hb
  · intro hb
    exact ⟨r,hr,hb⟩

theorem unique_seed_recovery {I Out : Type} (legal : (I → Bool) → Bool)
    (f : (I → Bool) → Out) (r guess : I → Bool) (y : Out)
    (hr : legal r = true) (hu : ∀ s, legal s = true → s = r)
    (hf : f r = y)
    (ha : ∀ i, (guess i = true) ↔ bitPred legal (fun s i => s i) i) :
    f guess = y := by
  have eq : guess = r := by
    funext i
    have h := (ha i).trans (unique_bits legal (fun s i => s i) r hr hu i)
    cases hg : guess i <;> cases hb : r i <;> simp [hg,hb] at h ⊢
  rw [eq,hf]

/-- Each query can be assigned to at most one genuine target even though there
    may be arbitrary unrelated queries outside the good event. -/
theorem unique_target {S Y : Type} (legal : S → Bool) (F : S → Y)
    (r : S) (hr : legal r = true) (hu : ∀ s, legal s = true → s = r)
    (a b : Y) (ha : ∃ s, legal s = true ∧ F s = a)
    (hb : ∃ s, legal s = true ∧ F s = b) : a = b := by
  obtain ⟨s,hs,hsa⟩ := ha
  obtain ⟨t,ht,htb⟩ := hb
  rw [hu s hs] at hsa
  rw [hu t ht] at htb
  exact hsa.symm.trans htb

/-- The summed per-seed mass on good disjoint query fibres is bounded by
    the pointwise likelihood-ratio cap. Finite integer numerators. -/
theorem sum_domination {Q : Type} (qs : List Q) (planted uniform : Q → Nat) (K : Nat)
    (h : ∀ q ∈ qs, planted q ≤ K * uniform q) :
    (qs.map planted).sum ≤ K * (qs.map uniform).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have a := h q (by simp)
    have b := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem weighted_error_budget (J I E D : Nat) (hJ : J > 0)
    (h : 32768 * I * J * E ≤ D) :
    1024 * I * E * (32 * J) ≤ D := by
  simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

#print axioms survives_iff
#print axioms unique_bits
#print axioms unique_seed_recovery
#print axioms unique_target
#print axioms sum_domination
#print axioms weighted_error_budget
end R2745
