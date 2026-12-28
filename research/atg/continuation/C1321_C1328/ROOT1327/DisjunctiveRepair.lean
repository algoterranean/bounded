import PaperII
namespace ROOT1327
open ATG.PaperII

/-- The finite menu may have polynomially many entries, rather than a
fixed proof constant: the index is an ordinary quantified word/number. -/
theorem negative_continuation_equiv
    {W Z : Type} (w0 : W) (z0 : Z)
    (B : Prop) (m : Nat) (V : Nat → W → Prop) (C : Z → Prop) :
    ((B ∧ (∀ j, j < m → ∀ w, ¬ V j w)) → ∃ z, C z) ↔
    ∃ j w z, ¬ B ∨ (j < m ∧ V j w) ∨ C z := by
  classical
  constructor
  · intro h
    by_cases hb : B
    · by_cases hv : ∃ j, j < m ∧ ∃ w, V j w
      · obtain ⟨j,hj,w,hw⟩ := hv
        exact ⟨j,w,z0,Or.inr (Or.inl ⟨hj,hw⟩)⟩
      · have hn : ∀ j, j < m → ∀ w, ¬ V j w := by
          intro j hj w hw
          exact hv ⟨j,hj,w,hw⟩
        obtain ⟨z,hz⟩ := h ⟨hb,hn⟩
        exact ⟨0,w0,z,Or.inr (Or.inr hz)⟩
    · exact ⟨0,w0,z0,Or.inl hb⟩
  · rintro ⟨j,w,z,h⟩ ⟨hb,hn⟩
    rcases h with h | h | h
    · exact False.elim (h hb)
    · exact False.elim (hn j h.1 w h.2)
    · exact ⟨z,h⟩

/-- When every continuation in the extracted finite alternatives is too
short to be honest, some candidate in the local menu verifies. -/
theorem short_continuations_force_repair {W Z : Type}
    (B : Prop) (m : Nat) (V : Nat → W → Prop) (C : Z → Prop)
    (size : Z → Nat) (cap : Nat)
    (hb : B) (long : ∀ z, C z → cap < size z)
    (alts : List (Nat × W × Z))
    (bounded : ∀ a ∈ alts, size a.2.2 ≤ cap)
    (wins : ∃ a ∈ alts, ¬B ∨ (a.1 < m ∧ V a.1 a.2.1) ∨ C a.2.2) :
    ∃ a ∈ alts, a.1 < m ∧ V a.1 a.2.1 := by
  obtain ⟨a,ha,h⟩ := wins
  rcases h with h | h | h
  · exact False.elim (h hb)
  · exact ⟨a,ha,h⟩
  · exact False.elim (Nat.not_lt_of_ge (bounded a ha) (long a.2.2 h))

/-- The witness need not belong to the actually failed query key, if it
repairs an independently verified unpatched class. -/
theorem repair_new_class {K W : Type} (V : K → W → Prop)
    (solved : K → Prop)
    (sound : ∀ k, solved k → ∃ w, V k w)
    (k : K) (w : W) (hn : ¬ solved k) (hv : V k w) :
    (∀ q, (solved q ∨ q = k) → ∃ a, V q a) ∧
      ¬ (∀ q, (solved q ∨ q = k) → solved q) := by
  constructor
  · intro q h
    rcases h with h | h
    · exact sound q h
    · subst q
      exact ⟨w,hv⟩
  · intro h
    exact hn (h k (Or.inr rfl))

theorem bounded_strict_growth_impossible (M : Nat) (potential : Nat → Nat)
    (bound : ∀ i, potential i ≤ M)
    (grow : ∀ i, potential i < potential (i+1)) : False := by
  have h : ∀ i, i ≤ potential i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have hg := grow i
      omega
  have h0 := h (M+1)
  have h1 := bound (M+1)
  omega

/-- Removing a raw tautology leaves a formula unconstrained on its own
particular variable and is harmless for satisfying assignment extension.
Use the original marked verifier for the eventual checked witness. -/
theorem taut_clause_any (a : Word) (i : Nat) (h : i < a.length) :
    ([⟨i,true⟩,⟨i,false⟩] : List Literal).any (litTrue a) = true := by
  unfold litTrue
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases e : a[i]? with
  | none =>
    have hh : a[i]? ≠ none := by simp [h]
    contradiction
  | some b => cases b <;> decide

#print axioms negative_continuation_equiv
#print axioms short_continuations_force_repair
#print axioms repair_new_class
#print axioms bounded_strict_growth_impossible
#print axioms taut_clause_any
end ROOT1327
