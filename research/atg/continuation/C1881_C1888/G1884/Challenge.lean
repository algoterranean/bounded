import Std
namespace G1884

inductive Challenge (F W C : Type) where
  | conflict (f : F) (w : W) (c : C)
  | demand (f : F)
  | dummy

def Good {F W C D : Type} (val : F → W → Prop)
    (neg : F → C → Prop) (req : F → D → Prop) :
    Challenge F W C → D → Prop
  | .conflict f w c, _ => ¬ (val f w ∧ neg f c)
  | .demand f, d => req f d
  | .dummy, _ => True

/-- One exact alternating open challenge relation, with uncapped safety
represented by the original neg predicate, and fixed cap inside req. -/
theorem challenge_equiv {F W C D : Type} (dum : D)
    (val : F → W → Prop) (neg : F → C → Prop) (req : F → D → Prop) :
    ((∀ f w c, ¬ (val f w ∧ neg f c)) ∧ (∀ f, ∃ d, req f d)) ↔
      ∀ x, ∃ d, Good val neg req x d := by
  constructor
  · intro h x
    cases x with
    | conflict f w c => exact ⟨dum,h.1 f w c⟩
    | demand f => exact h.2 f
    | dummy => exact ⟨dum,True.intro⟩
  · intro h
    constructor
    · intro f w c
      obtain ⟨_,hd⟩ := h (.conflict f w c)
      exact hd
    · intro f
      exact h (.demand f)

def play {Q D : Type} (good : Q → D → Prop) (learner : List D → Q) :
    Nat → List D → Prop
  | 0, _ => True
  | n+1, h => ∃ d, good (learner h) d ∧ play good learner n (h ++ [d])

/-- Any model satisfying all challenges has actual finite responses to any
fixed-depth deterministic challenge learner; no internal iteration premise. -/
theorem total_finite_play {Q D : Type} (good : Q → D → Prop)
    (learner : List D → Q) (total : ∀ q, ∃ d, good q d)
    (n : Nat) (h : List D) : play good learner n h := by
  induction n generalizing h with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨d,hd⟩ := total (learner h)
    exact ⟨d,hd,ih (h ++ [d])⟩

def less : List Bool → List Bool → Bool
  | a::as, b::bs => if a == b then less as bs else !a && b
  | _, _ => false

/-- An actual lex-smaller witness identifies an old prefix-zero branch. -/
theorem first_branch (x y : List Bool) (h : less x y = true) :
    ∃ p xs ys, x = p ++ false :: xs ∧ y = p ++ true :: ys := by
  induction x generalizing y with
  | nil => simp [less] at h
  | cons a xs ih =>
    cases y with
    | nil => simp [less] at h
    | cons b ys =>
      cases a <;> cases b
      · simp [less] at h
        obtain ⟨p,u,v,hu,hv⟩ := ih ys h
        exact ⟨false::p,u,v,by simp [hu],by simp [hv]⟩
      · exact ⟨[],xs,ys,rfl,rfl⟩
      · simp [less] at h
      · simp [less] at h
        obtain ⟨p,u,v,hu,hv⟩ := ih ys h
        exact ⟨true::p,u,v,by simp [hu],by simp [hv]⟩

/-- A certificate of no smaller genuine witness fixes the least one,
not merely an asserted positive polarity. -/
theorem minimum_persistent {W : Type} (val1 val2 : W → Prop)
    (lt : W → W → Prop) (w : W) (old : val1 w)
    (preserve : val1 w → val2 w)
    (safeLess : ∀ z, val2 z → lt z w → False) :
      val2 w ∧ ∀ z, val2 z → ¬ lt z w :=
  ⟨preserve old,fun z hz hlt => safeLess z hz hlt⟩

#print axioms challenge_equiv
#print axioms total_finite_play
#print axioms first_branch
#print axioms minimum_persistent
end G1884
