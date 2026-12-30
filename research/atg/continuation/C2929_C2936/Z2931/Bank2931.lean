import Std
namespace ATG.C2931

/-- For any bank, even an inaccurate one, the NP-query soundness
filter prevents a false positive for the Sigma2 target. -/
theorem bank_never_false_yes {F Y I C W : Type}
    (query : Y → F) (val : F → W → Prop) (accept : I → F → C → Prop)
    (sound : I → Prop)
    (sound_exact : ∀ i, sound i ↔ ¬ ∃ f w c, val f w ∧ accept i f c)
    (yes : ∃ y i c, sound i ∧ accept i (query y) c) :
    ∃ y, ¬ ∃ w, val (query y) w := by
  obtain ⟨y,i,c,hs,ha⟩ := yes
  refine ⟨y,?_⟩
  intro ⟨w,hw⟩
  exact (sound_exact i).mp hs ⟨query y,w,c,hw,ha⟩

/-- A uniformly good bank has a correct advice index; then all true
Sigma2 positives are accepted, with no need for correct wrong advice. -/
theorem bank_complete_good {F Y I C W : Type}
    (query : Y → F) (val : F → W → Prop) (accept : I → F → C → Prop)
    (sound : I → Prop)
    (sound_exact : ∀ i, sound i ↔ ¬ ∃ f w c, val f w ∧ accept i f c)
    (i : I)
    (correct : ∀ f, (¬ ∃ w, val f w) ↔ ∃ c, accept i f c)
    (target : ∃ y, ¬ ∃ w, val (query y) w) :
    ∃ y j c, sound j ∧ accept j (query y) c := by
  obtain ⟨y,hy⟩ := target
  obtain ⟨c,hc⟩ := (correct (query y)).mp hy
  refine ⟨y,i,c,?_,hc⟩
  apply (sound_exact i).mpr
  intro ⟨f,w,c',hw,ha⟩
  exact (correct f).mpr ⟨_,ha⟩ ⟨w,hw⟩

/-- Two one-sided tests (for a language and its complement), on arbitrary
banks, give a zero-error partial answer. Failure is explicit. -/
def combine (positive negative : Bool) : Option Bool :=
  if positive then some true else if negative then some false else none

theorem combine_correct (p : Prop) (yes no : Bool)
    (hy : yes = true → p) (hn : no = true → ¬p)
    (b : Bool) (h : combine yes no = some b) : b = true ↔ p := by
  cases yes <;> cases no <;> simp [combine] at h
  · subst b; exact ⟨fun hf => False.elim (Bool.noConfusion hf),fun hp => False.elim (hn rfl hp)⟩
  · subst b; exact ⟨fun _ => hy rfl,fun _ => rfl⟩
  · subst b; exact ⟨fun _ => hy rfl,fun _ => rfl⟩

#print axioms bank_never_false_yes
#print axioms bank_complete_good
#print axioms combine_correct
end ATG.C2931
