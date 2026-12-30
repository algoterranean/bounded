import Std

namespace ROOT2959

/-- Generic bounded list + exact internal counterexample mask.
If one sampled candidate is genuinely good even in the ambient structure,
its slot is unmarked. Any valid unmarked slot has no represented violating
challenge. This does not require the ambient good slot itself be represented. -/
theorem unmarked_exists {I Y Z : Type}
    (candidate : I → Y) (Legal : I → Prop)
    (mark : I → Bool) (R : Y → Z → Prop)
    (sound : ∀ i, mark i=true → ∃ z, ¬ R (candidate i) z)
    (ambient : ∃ i, Legal i ∧ ∀ z, R (candidate i) z) :
    ∃ i, Legal i ∧ mark i=false := by
  obtain ⟨i,hi,hR⟩ := ambient
  cases hm : mark i with
  | false => exact ⟨i,hi,hm⟩
  | true =>
    obtain ⟨z,hz⟩ := sound i hm
    exact False.elim (hz (hR z))

theorem unmarked_internal_valid {I Y Z : Type}
    (candidate : I → Y) (mark : I → Bool)
    (Rep : Z → Prop) (R : Y → Z → Prop)
    (complete : ∀ i z, Rep z → ¬ R (candidate i) z → mark i=true)
    {i : I} (hm : mark i=false) :
    ∀ z, Rep z → R (candidate i) z := by
  classical
  intro z hz
  apply Classical.byContradiction
  intro hR
  have h := complete i z hz hR
  simp_all

/-- Exact Boolean mask scan produces a candidate from an explicit list,
without the choice of an ambient index as an input. -/
def firstUnmarked (xs : List Bool) : Option Nat :=
  match xs with
  | [] => none
  | false::_ => some 0
  | true::ys => Option.map Nat.succ (firstUnmarked ys)

theorem firstUnmarked_some (xs : List Bool)
    (h : false ∈ xs) : ∃ i, firstUnmarked xs=some i := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    cases b with
    | false => exact ⟨0,rfl⟩
    | true =>
      have hf : false ∈ bs := by simpa using h
      obtain ⟨i,hi⟩ := ih hf
      exact ⟨i+1,by simp [firstUnmarked,hi]⟩

/-- In the actual generated hull, any represented collision pair would be
a successful attacker event, excluded by the selected small-event ideal.
Then the actual hash is injective on its represented domain, even though
it is globally compressing. -/
theorem internal_injection {X Y : Type} (Rep : X → Prop) (h : X → Y)
    (noCollision : ¬ ∃ x y, Rep x ∧ Rep y ∧ x≠y ∧ h x=h y) :
    ∀ x y, Rep x → Rep y → h x=h y → x=y := by
  classical
  intro x y hx hy hxy
  by_cases he : x=y
  · exact he
  · exact False.elim (noCollision ⟨x,y,hx,hy,he,hxy⟩)

#print axioms unmarked_exists
#print axioms unmarked_internal_valid
#print axioms firstUnmarked_some
#print axioms internal_injection
end ROOT2959
