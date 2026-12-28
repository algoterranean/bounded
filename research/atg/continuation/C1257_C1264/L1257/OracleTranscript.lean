import Std

namespace CycleL1257

def actual (truth : List Bool → Bool) : Nat → List Bool → List Bool
  | 0, _ => []
  | n+1, pre =>
      let answer := truth pre
      answer :: actual truth n (pre ++ [answer])

def fullFeasible (truth : List Bool → Bool) : List Bool → List Bool → Prop
  | _, [] => True
  | pre, b::bs => b = truth pre ∧ fullFeasible truth (pre ++ [b]) bs

def positiveFeasible (truth : List Bool → Bool) : List Bool → List Bool → Prop
  | _, [] => True
  | pre, b::bs =>
      (b = true → truth pre = true) ∧ positiveFeasible truth (pre ++ [b]) bs

def lexLE : List Bool → List Bool → Prop
  | [], [] => True
  | b::bs, c::cs => (b = false ∧ c = true) ∨ (b = c ∧ lexLE bs cs)
  | _, _ => False

theorem full_unique (truth : List Bool → Bool) (pre bs : List Bool)
    (h : fullFeasible truth pre bs) :
    bs = actual truth bs.length pre := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    have he := h.1
    have hr := ih (pre ++ [b]) h.2
    simp only [List.length_cons, actual]
    rw [← he, ← hr]

theorem actual_positive (truth : List Bool → Bool) (pre : List Bool) (n : Nat) :
    positiveFeasible truth pre (actual truth n pre) := by
  induction n generalizing pre with
  | zero => trivial
  | succ n ih =>
    simp only [actual, positiveFeasible]
    exact ⟨fun h => h, ih (pre ++ [truth pre])⟩

theorem positive_le_actual (truth : List Bool → Bool) (pre bs : List Bool)
    (h : positiveFeasible truth pre bs) :
    lexLE bs (actual truth bs.length pre) := by
  induction bs generalizing pre with
  | nil => trivial
  | cons b bs ih =>
    simp only [List.length_cons, actual, lexLE]
    by_cases he : b = truth pre
    · right
      refine ⟨he, ?_⟩
      rw [← he]
      exact ih (pre ++ [b]) h.2
    · left
      cases hb : b <;> cases ht : truth pre
      · exact False.elim (he (hb.trans ht.symm))
      · exact ⟨rfl, rfl⟩
      · have hv := h.1 hb
        rw [ht] at hv
        contradiction
      · exact False.elim (he (hb.trans ht.symm))

theorem lex_antisymm (xs ys : List Bool)
    (hxy : lexLE xs ys) (hyx : lexLE ys xs) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [lexLE] at hxy
  | cons x xs ih =>
    cases ys with
    | nil => simp [lexLE] at hxy
    | cons y ys =>
      simp only [lexLE] at hxy hyx
      rcases hxy with hxy | hxy <;> rcases hyx with hyx | hyx
      · exact False.elim (Bool.noConfusion (hxy.1.symm.trans hyx.2))
      · exact False.elim (Bool.noConfusion (hxy.1.symm.trans (hyx.1.symm.trans hxy.2)))
      · exact False.elim (Bool.noConfusion (hyx.1.symm.trans (hxy.1.symm.trans hyx.2)))
      · have ht := ih ys hxy.2 hyx.2
        rw [hxy.1, ht]

theorem actual_length (truth : List Bool → Bool) (n : Nat) (pre : List Bool) :
    (actual truth n pre).length = n := by
  induction n generalizing pre with
  | zero => rfl
  | succ n ih =>
    simp [actual, ih]

theorem positive_max_unique (truth : List Bool → Bool) (pre bs : List Bool)
    (h : positiveFeasible truth pre bs)
    (hmax : ∀ ys, ys.length = bs.length → positiveFeasible truth pre ys →
      lexLE ys bs) :
    bs = actual truth bs.length pre := by
  apply lex_antisymm
  · exact positive_le_actual truth pre bs h
  · exact hmax _ (actual_length truth bs.length pre) (actual_positive truth pre bs.length)

#print axioms positive_max_unique
#print axioms actual_length
#print axioms lex_antisymm
#print axioms full_unique
#print axioms actual_positive
#print axioms positive_le_actual
end CycleL1257
