import PaperII
namespace ROOT1319
open ATG.PaperII

/-- The literal empty physical word lacks even a marker. -/
theorem empty_challenge_invalid (F : Word) : ¬ markedVerifierGraph F [] := by
  rintro ⟨b,h,_⟩
  have := congrArg List.length h
  simp at this

section
variable {K W Z : Type} (R : K → Z → Prop) (N : K → Z → Prop) (V : K → W → Prop)
/-- R is the entire witness-independent record/guard/legal-code/clock check;
    N means an active marked NO; the only challenge-dependent check is invalidity. -/
def Check (k : K) (w : W) (z : Z) : Prop := R k z ∧ (N k z → ¬ V k w)

theorem empty_check (w0 : W) (h0 : ∀ k, ¬ V k w0) (k : K) (z : Z) :
    Check R N V k w0 z ↔ R k z := by
  constructor
  · exact And.left
  · intro h
    exact ⟨h, fun _ => h0 k⟩

theorem failed_check (k : K) (w : W) (z : Z) :
    ¬ Check R N V k w z ↔ ¬ R k z ∨ (N k z ∧ V k w) := by
  classical
  unfold Check
  by_cases hr : R k z <;> by_cases hn : N k z <;> by_cases hv : V k w <;>
    simp [hr,hn,hv]

theorem reuse_dominated (k : K) (w v : W) (z : Z) (h : Check R N V k w z)
    (dom : V k v → V k w) : Check R N V k v z :=
  ⟨h.1,fun hn hv => h.2 hn (dom hv)⟩

theorem reuse_after_valid (k : K) (w v : W) (z : Z)
    (h : Check R N V k w z) (hw : V k w) : Check R N V k v z :=
  ⟨h.1,fun hn => False.elim (h.2 hn hw)⟩

/-- A finite challenge list after simultaneous substitution of cached records.
    origin i is a first occurrence, with the same raw key and record. -/
theorem cached_failure {n : Nat} (key : Fin n → K) (wit : Fin n → W)
    (rec : Fin n → Z) (origin : Fin n → Fin n)
    (hkey : ∀ i, key (origin i) = key i)
    (hrec : ∀ i, rec (origin i) = rec i)
    (hfirst : ∀ i, origin (origin i) = origin i)
    (wins : ∃ i, ¬ Check R N V (key i) (wit i) (rec i)) :
    (∃ j, origin j = j ∧ ¬ R (key j) (rec j)) ∨
      (∃ i, N (key i) (rec i) ∧ V (key i) (wit i)) := by
  obtain ⟨i,hi⟩ := wins
  rcases (failed_check R N V (key i) (wit i) (rec i)).mp hi with hr | hw
  · left
    exact ⟨origin i,hfirst i,by rw [hkey i,hrec i]; exact hr⟩
  · right
    exact ⟨i,hw⟩

/-- All true first-record checks plus universal winning consequence force an
    actual returned NO with an actual valid challenge, not a malformed record. -/
theorem honest_cached_failure {n : Nat} (key : Fin n → K) (wit : Fin n → W)
    (rec : Fin n → Z) (origin : Fin n → Fin n)
    (hkey : ∀ i, key (origin i) = key i)
    (hrec : ∀ i, rec (origin i) = rec i)
    (hfirst : ∀ i, origin (origin i) = origin i)
    (honest : ∀ i, origin i = i → R (key i) (rec i))
    (wins : ∃ i, ¬ Check R N V (key i) (wit i) (rec i)) :
    ∃ i, N (key i) (rec i) ∧ V (key i) (wit i) := by
  rcases cached_failure R N V key wit rec origin hkey hrec hfirst wins with h | h
  · obtain ⟨j,hj,hbad⟩ := h
    exact False.elim (hbad (honest j hj))
  · exact h

/-- If the native first-terminal status is immutable, a witnessed NO cannot
    be repaired by supplying a different complete record for the same key. -/
theorem unrecoverable_reply (k : K) (w : W) (z : Z)
    (stable : ∀ x y, R k x → R k y → N k x → N k y)
    (hr : R k z) (hn : N k z) (hw : V k w) :
    ∀ z', ¬ Check R N V k w z' := by
  intro z' h
  exact h.2 (stable z z' hr h.1 hn) hw

/-- The only active repeat after passing the earlier record is a first
    valid-witness upgrade of an originally invalid NO challenge. -/
theorem repeat_upgrade (k : K) (w v : W) (z : Z)
    (prior : Check R N V k w z) (fail : ¬ Check R N V k v z) :
    N k z ∧ ¬ V k w ∧ V k v := by
  rcases (failed_check R N V k v z).mp fail with hr | h
  · exact False.elim (hr prior.1)
  · exact ⟨h.1,prior.2 h.1,h.2⟩
end
#print axioms empty_challenge_invalid
#print axioms cached_failure
#print axioms honest_cached_failure
#print axioms unrecoverable_reply
#print axioms repeat_upgrade
end ROOT1319
