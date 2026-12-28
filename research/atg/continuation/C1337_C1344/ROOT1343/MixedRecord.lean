import Std
namespace ROOT1343

/-- If a genuine easy positive is declined early only through a
hard-family recognition, its own easy witness is a valid hard-index patch. -/
theorem easy_failure_is_hard_patch {K W : Type}
    (g : Nat → Nat → K) (V : K → W → Prop)
    (F : K) (a : W) (k : Nat) (earlyNo : Prop)
    (valid : V F a)
    (recog : earlyNo → ∃ j n, j < k ∧ g j n = F)
    (failed : earlyNo) :
    ∃ j n, j < k ∧ V (g j n) a := by
  obtain ⟨j,n,hj,hF⟩ := recog failed
  exact ⟨j,n,hj,by rwa [hF]⟩

/-- Candidate-independent honest record and deterministic NO label
suffice to transport an already valid old check to a bounded record. -/
def Check {Z : Type} (R No : Z → Prop) (v : Prop) (z : Z) :
    Prop := R z ∧ (No z → ¬ v)

theorem bounded_record_transport {Z : Type} (R No : Z → Prop)
    (v : Prop) (z z' : Z)
    (old : Check R No v z) (honest : R z')
    (same : No z' → No z) :
    Check R No v z' :=
  ⟨honest,fun h => old.2 (same h)⟩

theorem positive_short_record {Z : Type} (R No : Z → Prop)
    (v : Prop) (z : Z) (honest : R z) (yes : ¬ No z) :
    Check R No v z :=
  ⟨honest,fun h => False.elim (yes h)⟩

/-- All positive challenges or all hard-domain challenges may use one
chosen honest record; only a negative outside both domains remains. -/
theorem remaining_uncovered_negative
    {K W Z : Type} (V : K → W → Prop)
    (Hard : K → Prop) (Good : K → W → Z → Prop)
    (pos : ∀ F w, V F w → ∃ z, Good F w z)
    (hard : ∀ F w, Hard F → ∃ z, Good F w z)
    (F : K) (w : W) (miss : ¬ ∃ z, Good F w z) :
    ¬ V F w ∧ ¬ Hard F :=
  ⟨fun hv => miss (pos F w hv),fun hh => miss (hard F w hh)⟩

#print axioms easy_failure_is_hard_patch
#print axioms bounded_record_transport
#print axioms positive_short_record
#print axioms remaining_uncovered_negative
end ROOT1343
