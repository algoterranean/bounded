import GuardedSubpowerTerminal

/-! Single cap simultaneously dominates any countable family of sampled
subpower time envelopes while remaining subpower at the polynomial host.
No fixed stretched-log exponent or finite family restriction. -/
namespace ATG.GuardedSubpowerDiagonal
open PaperI.SubpowerAvoidance
noncomputable section

def SampleSubpower (f : Nat→Nat) : Prop :=
  ∀ d,∃ t₀,∀ t≥t₀,(f t)^d≤2^(t/4)

def prefixes (F : Nat→Nat→Nat) (t : Nat) : Nat→Nat
  | 0=>max 1 (F 0 t)
  | k+1=>max (prefixes F t k) (F (k+1) t)

theorem prefix_one (F : Nat→Nat→Nat) (t k : Nat) : 1≤prefixes F t k := by
  induction k with
  | zero=>exact le_max_left _ _
  | succ k ih=>exact ih.trans (le_max_left _ _)

theorem prefix_contains (F : Nat→Nat→Nat) (t k j : Nat) (hj : j≤k) :
    F j t≤prefixes F t k := by
  induction k with
  | zero=>have h : j=0 := by omega
          subst j;exact le_max_right _ _
  | succ k ih=>
    by_cases he:j=k+1
    · subst j;exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem max_pow_le {a b c d : Nat} (ha : a^d≤c) (hb : b^d≤c) :
    (max a b)^d≤c := by
  rcases le_total a b with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem prefix_pow (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) (k d : Nat) :
    ∃ t₀,∀ t≥t₀,(prefixes F t k)^d≤2^(t/4) := by
  induction k with
  | zero=>
    obtain ⟨a,ha⟩:=hF 0 d
    exact ⟨a,fun t ht=>max_pow_le (show 1^d≤2^(t/4) from by simp only [one_pow]; exact Nat.pow_pos (by decide)) (ha t ht)⟩
  | succ k ih=>
    obtain ⟨a,ha⟩:=ih
    obtain ⟨b,hb⟩:=hF (k+1) d
    exact ⟨max a b,fun t ht=>max_pow_le (ha t ((le_max_left _ _).trans ht))
      (hb t ((le_max_right _ _).trans ht))⟩

abbrev good (F : Nat→Nat→Nat) (t k : Nat) : Prop :=
    (prefixes F t k)^k≤2^(t/4)
def diagonalIndex (F : Nat→Nat→Nat) (t : Nat) : Nat :=
  Nat.findGreatest (good F t) t
def diagonalValue (F : Nat→Nat→Nat) (t : Nat) : Nat :=
  prefixes F t (diagonalIndex F t)

theorem diagonal_good (F : Nat→Nat→Nat) (t : Nat) :
    good F t (diagonalIndex F t) := by
  exact Nat.findGreatest_spec (Nat.zero_le t) (show good F t 0 from by simp only [good,pow_zero]; exact Nat.pow_pos (by decide))

theorem diagonal_index_eventual (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) (k : Nat) :
    ∃ t₀,∀ t≥t₀,k≤diagonalIndex F t := by
  obtain ⟨a,ha⟩:=prefix_pow F hF k k
  exact ⟨max a k,fun t ht=>Nat.le_findGreatest ((le_max_right _ _).trans ht)
    (show good F t k from ha t ((le_max_left _ _).trans ht))⟩

theorem diagonal_dominates (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) (j : Nat) :
    ∃ t₀,∀ t≥t₀,F j t≤diagonalValue F t := by
  obtain ⟨a,ha⟩:=diagonal_index_eventual F hF j
  exact ⟨a,fun t ht=>prefix_contains _ _ _ _ (ha t ht)⟩

theorem diagonal_subpower (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) :
    SampleSubpower (diagonalValue F) := by
  intro d
  obtain ⟨a,ha⟩:=diagonal_index_eventual F hF d
  refine ⟨a,fun t ht=>?_⟩
  have hp : 0<diagonalValue F t := prefix_one F t _
  exact (Nat.pow_le_pow_right hp (ha t ht)).trans (diagonal_good F t)

def diagonalCap (F : Nat→Nat→Nat) (n : Nat) := diagonalValue F (Nat.log 2 n/2)

theorem diagonal_at (F : Nat→Nat→Nat) (t : Nat) :
    diagonalCap F (2^(2*t))=diagonalValue F t := by
  unfold diagonalCap
  rw [Nat.log_pow (by decide : 1<2)]
  simp

theorem diagonalCap_subpower (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) :
    SubpowerCap (diagonalCap F) := by
  intro d
  obtain ⟨a,ha⟩:=diagonal_subpower F hF d
  exact ⟨a,fun t ht=>by rw [diagonal_at];exact ha t ht⟩

theorem diagonalCap_dominates (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) (j : Nat) :
    ∃ t₀,∀ t≥t₀,F j t≤diagonalCap F (2^(2*t)) := by
  obtain ⟨a,ha⟩:=diagonal_dominates F hF j
  exact ⟨a,fun t ht=>by rw [diagonal_at];exact ha t ht⟩

/-- One actual cap for all countably many subpower bounds, with the exact
natural sampled notion required by the independent lower bound. -/
theorem countable_subpower_envelope (F : Nat→Nat→Nat) (hF : ∀ j,SampleSubpower (F j)) :
    ∃ H : Nat→Nat,SubpowerCap H ∧
      ∀ j,∃ t₀,∀ t≥t₀,F j t≤H (2^(2*t)) :=
  ⟨diagonalCap F,diagonalCap_subpower F hF,diagonalCap_dominates F hF⟩

#print axioms prefix_one
#print axioms prefix_contains
#print axioms max_pow_le
#print axioms prefix_pow
#print axioms diagonal_good
#print axioms diagonal_index_eventual
#print axioms diagonal_dominates
#print axioms diagonal_subpower
#print axioms diagonal_at
#print axioms diagonalCap_subpower
#print axioms diagonalCap_dominates
#print axioms countable_subpower_envelope
end
end ATG.GuardedSubpowerDiagonal
