import PaperIIPCMNativeCert

namespace D2810
open PaperI.Native ATG.PaperII ATG.PaperII.PCMNativeCert

structure Stage where
  formula : Word
  submitted : Word
  extra : List Word

def candidates (s : Stage) := s.submitted :: s.extra

def firstMenu (F : Word) : List Stage → Option (List Word)
  | [] => none
  | s::ss => if s.formula == F then some (candidates s) else firstMenu F ss

def choose (F : Word) : List Word → Option Word
  | [] => none
  | w::ws => if RawParser.verify F w then some w else choose F ws

theorem first_preserved (F : Word) (ss ts : List Stage) (menu : List Word)
    (h : firstMenu F ss = some menu) :
    firstMenu F (ss++ts) = some menu := by
  induction ss with
  | nil => simp [firstMenu] at h
  | cons s ss ih =>
    by_cases hF : s.formula = F
    · simpa [firstMenu,hF] using h
    · simp [firstMenu,hF] at h ⊢
      exact ih h

theorem first_at_new (F : Word) (ss : List Stage) (s : Stage)
    (h : firstMenu F ss = none) (hs : s.formula = F) :
    firstMenu F (ss++[s]) = some (candidates s) := by
  induction ss with
  | nil => simp [firstMenu,hs]
  | cons t ts ih =>
    by_cases ht : t.formula = F
    · simp [firstMenu,ht] at h
    · simp [firstMenu,ht] at h ⊢
      exact ih h

theorem chosen_valid (F : Word) (ws : List Word) (a : Word)
    (h : choose F ws = some a) : RawParser.verify F a = true := by
  induction ws with
  | nil => simp [choose] at h
  | cons w ws ih =>
    by_cases hw : RawParser.verify F w = true
    · simp [choose,hw] at h
      simpa [←h] using hw
    · simp [choose,hw] at h
      exact ih h

theorem none_invalid (F w : Word) (ws : List Word)
    (hw : w ∈ ws) (h : choose F ws = none) :
    RawParser.verify F w = false := by
  induction ws with
  | nil => simp at hw
  | cons x xs ih =>
    by_cases hx : RawParser.verify F x = true
    · simp [choose,hx] at h
    · simp [choose,hx] at h
      rcases List.mem_cons.mp hw with rfl|hm
      · cases h:RawParser.verify F w <;> simp_all
      · exact ih hm h

theorem first_submitted_mem (s : Stage) : s.submitted ∈ candidates s := by
  simp [candidates]

/-- No condition on the formula-selection procedure: only on actual
positive repeated submitted witness recoverability from the first menu. -/
theorem exact_reply_passes (E F w : Word) (c : Cert) (ws : List Word)
    (hd : decision E F c = some ((choose F ws).isSome))
    (repeatDescent : RawParser.verify F w = true →
      ∃ a ∈ ws, RawParser.verify F a = true) :
    (decision E F c = some true ∧ ∃ a, RawParser.verify F a = true) ∨
    (decision E F c = some false ∧ RawParser.verify F w = false) := by
  cases h : choose F ws with
  | some a =>
    left
    exact ⟨by simpa [h] using hd,⟨a,chosen_valid F ws a h⟩⟩
  | none =>
    right
    refine ⟨by simpa [h] using hd,?_⟩
    cases hw : RawParser.verify F w
    · rfl
    · obtain ⟨a,ha,hv⟩ := repeatDescent hw
      have hf := none_invalid F a ws ha h
      simp_all

theorem clock_budget (n d A elapsed : Nat) (hA : A≤d)
    (h : elapsed ≤ 2^(d-A)*(n+2)^A) : elapsed ≤ (n+2)^d := by
  calc
    elapsed ≤ 2^(d-A)*(n+2)^A := h
    _ ≤ (n+2)^(d-A)*(n+2)^A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^d := by rw [←Nat.pow_add]; congr 1; omega

#print axioms first_preserved
#print axioms first_at_new
#print axioms chosen_valid
#print axioms none_invalid
#print axioms first_submitted_mem
#print axioms exact_reply_passes
#print axioms clock_budget
end D2810
