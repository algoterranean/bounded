import Std
namespace Z2403
def path (next : Nat→Option Nat) : Nat→Option Nat
  | 0 => some 0
  | z+1 => (path next z).bind next
def reach (next : Nat→Option Nat) (z x : Nat) :=
  ∃ i≤z, path next i=some x

theorem connInitial (next : Nat→Option Nat) (x : Nat) :
    reach next 0 x ↔ x=0 := by
  constructor
  · rintro ⟨i,hi,hp⟩
    have e : i=0 := by omega
    subst i
    simp [path] at hp
    exact hp.symm
  · intro h; subst x
    exact ⟨0,Nat.le_refl 0,rfl⟩

theorem connRecurrence (next : Nat→Option Nat) (z x : Nat) :
    reach next (z+1) x ↔ reach next z x ∨ ∃ y, reach next z y ∧ next y=some x := by
  constructor
  · rintro ⟨i,hi,hp⟩
    by_cases h : i≤z
    · exact Or.inl ⟨i,h,hp⟩
    · have e : i=z+1 := by omega
      subst i
      change (path next z).bind next = some x at hp
      cases he : path next z with
      | none => simp [he] at hp
      | some y =>
        right
        exact ⟨y,⟨z,Nat.le_refl z,he⟩,by simpa [he] using hp⟩
  · rintro (h|⟨y,⟨i,hi,hp⟩,hn⟩)
    · obtain ⟨i,hi,hp⟩ := h
      exact ⟨i,by omega,hp⟩
    · refine ⟨i+1,by omega,?_⟩
      simp [path,hp,hn]

theorem boundedWitness (p : Nat→Prop) (a : Nat) (h : ∃ i<a, p i) :
    ∃ i≤a, p i := by obtain ⟨i,hi,hp⟩ := h; exact ⟨i,Nat.le_of_lt hi,hp⟩

theorem finiteAvoidanceContrapositive (F : Nat→Nat→Prop) (B : Nat)
    (omission : ¬ (∀ x≥B, ∃ t, F x t)) : ∃ x≥B, ∀ t, ¬ F x t := by
  classical
  apply Classical.byContradiction
  intro h
  apply omission
  intro x hx
  apply Classical.byContradiction
  intro hn
  exact h ⟨x,hx,fun t ht => hn ⟨t,ht⟩⟩

theorem appointmentContradiction (T : Nat) (yes pref : Nat→Prop) (v : Nat)
    (eqv : ∀ i≤T, yes i ↔ pref i)
    (zero : pref 0) (omits : ¬pref T)
    (next : ∀ i<T, pref i→pref (i+1))
    (sel : (v=0 ∧ ¬yes v) ∨ (v=T ∧ yes v) ∨
      (1≤v ∧ v≤T ∧ yes (v-1) ∧ ¬yes v)) : False := by
  rcases sel with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hv,ht,hp,hn⟩
  · exact h ((eqv 0 (by omega)).mpr zero)
  · exact omits ((eqv _ (by omega)).mp h)
  · have hpre : pref (v-1) := (eqv (v-1) (by omega)).mp hp
    have hpost := next (v-1) (by omega) hpre
    have e : v-1+1=v := by omega
    rw [e] at hpost
    exact hn ((eqv v ht).mpr hpost)
#print axioms connInitial
#print axioms connRecurrence
#print axioms boundedWitness
#print axioms finiteAvoidanceContrapositive
#print axioms appointmentContradiction
end Z2403
