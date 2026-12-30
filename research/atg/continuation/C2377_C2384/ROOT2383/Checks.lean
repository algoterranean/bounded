import Std

namespace RepresentationInvariant

def Boundary (y : Nat → Bool) (T : Nat) : Prop :=
  y 0 = false ∨ y T = true ∨
    ∃ t, t < T ∧ y t = true ∧ y (t+1) = false

theorem boundary_exists (y : Nat → Bool) (T : Nat) : Boundary y T := by
  induction T with
  | zero => cases h : y 0 <;> simp [Boundary, h]
  | succ n ih =>
    unfold Boundary at ih ⊢
    rcases ih with h | h | ⟨t, ht, h1, h2⟩
    · exact Or.inl h
    · cases hlast : y (n+1) with
      | true => exact Or.inr (Or.inl rfl)
      | false => exact Or.inr (Or.inr ⟨n, Nat.lt_succ_self n, h, hlast⟩)
    · exact Or.inr (Or.inr ⟨t, Nat.lt_trans ht (Nat.lt_succ_self n), h1, h2⟩)

theorem ambient_yes_agreement {Record : Type} (A : Record → Bool → Prop)
    (unique : ∀ r s b c, A r b → A s c → b = c)
    (r : Record) (v : Bool) (hr : A r v) :
    (∃ s, A s true) ↔ v = true := by
  constructor
  · rintro ⟨s, hs⟩
    exact unique r s v true hr hs
  · intro h
    exact ⟨r, h ▸ hr⟩

theorem appointment_contradiction (y : Nat → Bool) (P : Nat → Prop)
    (T : Nat) (init : P 0) (missing : ¬ P T)
    (step : ∀ t, t < T → P t → P (t+1))
    (agree : ∀ v, v ≤ T → (y v = true ↔ P v))
    (appointment : Boundary y T) : False := by
  rcases appointment with z | last | ⟨t, ht, yes, no⟩
  · have h := (agree 0 (Nat.zero_le T)).mpr init
    rw [z] at h
    contradiction
  · exact missing ((agree T (Nat.le_refl T)).mp last)
  · have p := (agree t (Nat.le_of_lt ht)).mp yes
    have h := (agree (t+1) (Nat.succ_le_of_lt ht)).mpr (step t ht p)
    rw [no] at h
    contradiction

-- Incidence truth does not need the rank of a token or unique literals.
theorem clause_occurrence_iff_incidence {Lit Var : Type}
    (occ : Lit → Prop) (name : Lit → Var) (sign : Lit → Bool)
    (assignment : Var → Bool) :
    (∃ l, occ l ∧ assignment (name l) = sign l) ↔
      ∃ v b, (∃ l, occ l ∧ name l = v ∧ sign l = b) ∧ assignment v = b := by
  constructor
  · rintro ⟨l, ho, ha⟩
    exact ⟨name l, sign l, ⟨l, ho, rfl, rfl⟩, ha⟩
  · rintro ⟨v, b, ⟨l, ho, hv, hb⟩, ha⟩
    exact ⟨l, ho, by rw [hv, hb]; exact ha⟩

theorem padded_row_iff_active_rows {Row : Type} (active : Row → Prop)
    (satisfied : Row → Prop) :
    (∀ r, active r → satisfied r) ↔ (∀ r, ¬ active r ∨ satisfied r) := by
  classical
  constructor
  · intro h r
    by_cases hr : active r
    · exact Or.inr (h r hr)
    · exact Or.inl hr
  · intro h r hr
    rcases h r with hn | hs
    · exact False.elim (hn hr)
    · exact hs

#print axioms boundary_exists
#print axioms ambient_yes_agreement
#print axioms appointment_contradiction
#print axioms clause_occurrence_iff_incidence
#print axioms padded_row_iff_active_rows
end RepresentationInvariant
