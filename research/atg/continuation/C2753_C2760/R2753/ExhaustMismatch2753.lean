import Std
namespace R2753

/-- Given a complete finite list of witnesses, return a particular accepting
    assignment if there is one. This is actual executable enumeration. -/
def findWitness {W : Type} (test : W → Bool) : List W → Option W
  | [] => none
  | w::ws => if test w then some w else findWitness test ws

theorem found_sound {W : Type} (test : W → Bool) (ws : List W) (w : W)
    (h : findWitness test ws = some w) : w ∈ ws ∧ test w = true := by
  induction ws with
  | nil => simp [findWitness] at h
  | cons v vs ih =>
    unfold findWitness at h
    split at h
    · rename_i hv
      cases h
      simp [hv]
    · obtain ⟨hm,ht⟩ := ih h
      simp [hm,ht]

theorem absent_sound {W : Type} (test : W → Bool) (ws : List W)
    (h : findWitness test ws = none) : ∀ w ∈ ws, test w = false := by
  induction ws with
  | nil => simp
  | cons v vs ih =>
    unfold findWitness at h
    split at h
    · contradiction
    · rename_i hv
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · simpa using hv
      · exact ih h w hw

def coValue {X W : Type} (V : X → W → Bool) (ws : List W) (x : X) : Bool :=
  (findWitness (V x) ws).isNone

def errors {X W : Type} (V : X → W → Bool) (ws : List W)
    (D : X → Bool) (xs : List X) : List X :=
  xs.filter (fun x => coValue V ws x != D x)

theorem errors_exact {X W : Type} (V : X → W → Bool) (ws : List W)
    (D : X → Bool) (xs : List X) (x : X) :
    x ∈ errors V ws D xs ↔ x ∈ xs ∧ coValue V ws x ≠ D x := by
  simp [errors]

/-- For the genuine witness universe, every mismatch has the exact
    co-nondeterministic polarity; no oracle call to a deterministic comparator. -/
theorem mismatch_polarity {X W : Type} (V : X → W → Bool) (ws : List W)
    (D : X → Bool) (xs : List X) (complete : ∀ w : W, w ∈ ws)
    (x : X) (h : x ∈ errors V ws D xs) :
    (D x = true ∧ ∃ w, V x w = true) ∨ (D x = false ∧ ∀ w, V x w = false) := by
  have he := (errors_exact V ws D xs x).mp h
  cases hw : findWitness (V x) ws with
  | none =>
    right
    refine ⟨?_, fun w => absent_sound (V x) ws hw w (complete w)⟩
    have hc : coValue V ws x = true := by simp [coValue,hw]
    have hd := he.2
    rw [hc] at hd
    cases h : D x <;> simp_all
  | some w =>
    left
    refine ⟨?_, ⟨w,(found_sound (V x) ws w hw).2⟩⟩
    have hc : coValue V ws x = false := by simp [coValue,hw]
    have hd := he.2
    rw [hc] at hd
    cases h : D x <;> simp_all

#print axioms found_sound
#print axioms absent_sound
#print axioms errors_exact
#print axioms mismatch_polarity
end R2753
