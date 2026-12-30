import Std

namespace L2150
-- Abstract finite clause sets as predicates with a strict subsumption
-- relation. Transitivity and irreflexivity are the two relevant facts.
def MinIn {α : Type} (S : α → Prop) (lt : α → α → Prop) (a : α) : Prop :=
  S a ∧ ¬ ∃ b, S b ∧ lt b a

theorem minimum_unchanged {α : Type} (M U S : α → Prop) (lt : α → α → Prop)
    (htrans : ∀ a b c, lt a b → lt b c → lt a c)
    (hMS : ∀ a, M a → S a) (hSU : ∀ a, S a → U a)
    (hopt : ∀ c, U c → ¬ M c → ∃ d, M d ∧ lt d c)
    (a : α) : MinIn S lt a ↔ MinIn M lt a := by
  classical
  constructor
  · intro h
    have ha : M a := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨d,hd,hlt⟩ := hopt a (hSU a h.1) hn
      exact h.2 ⟨d,hMS d hd,hlt⟩
    refine ⟨ha,?_⟩
    intro hit
    obtain ⟨b,hb,hba⟩ := hit
    exact h.2 ⟨b,hMS b hb,hba⟩
  · intro h
    refine ⟨hMS a h.1,?_⟩
    intro hit
    obtain ⟨b,hb,hba⟩ := hit
    by_cases hm : M b
    · exact h.2 ⟨b,hm,hba⟩
    · obtain ⟨d,hd,hdb⟩ := hopt b (hSU b hb) hm
      exact h.2 ⟨d,hd,htrans d b a hdb hba⟩

-- A local label emitted by at least one transition occurs in the path
-- union. A label avoided by every transition is absent from that union.
def unionLabels {α : Type} (xs : List (List α)) : List α := xs.flatten

theorem path_label_iff {α : Type} (xs : List (List α)) (a : α) :
    a ∈ unionLabels xs ↔ ∃ ys ∈ xs, a ∈ ys := by
  simp [unionLabels]

-- If every emitted clause is implied by a retained mandatory clause,
-- all assignments satisfying the mandatory core satisfy every path clause.
theorem implication_lift {Clause Assignment : Type}
    (core path : Clause → Prop) (sat : Assignment → Clause → Prop)
    (imp : ∀ c, path c → ∃ b, core b ∧ ∀ w, sat w b → sat w c)
    (w : Assignment) (hw : ∀ b, core b → sat w b) :
    ∀ c, path c → sat w c := by
  intro c hc
  obtain ⟨b,hb,hbc⟩ := imp c hc
  exact hbc w (hw b hb)

-- A cumulative cocycle scan whose potential is checked on every
-- certified transition can be evaluated at every prefix endpoint.
def scan {α : Type} (w : α → α → Bool) (start : α) : List α → Bool
  | [] => false
  | v::vs => xor (w start v) (scan w v vs)
def endpoint {α : Type} (start : α) : List α → α
  | [] => start
  | v::vs => endpoint v vs

theorem prefix_potential {α : Type} (p : α → Bool) (s : α) (xs : List α) :
    scan (fun a b => xor (p a) (p b)) s xs =
      xor (p s) (p (endpoint s xs)) := by
  induction xs generalizing s with
  | nil => cases h : p s <;> simp [scan,endpoint,h]
  | cons v vs ih =>
    simp only [scan,endpoint,ih]
    cases h1 : p s <;> cases h2 : p v <;> cases h3 : p (endpoint v vs) <;> decide

#print axioms minimum_unchanged
#print axioms path_label_iff
#print axioms implication_lift
#print axioms prefix_potential
end L2150
