import Std
namespace C1194

-- Generic explicit clocked scheduler. The actual native Bad_s verifier is
-- supplied as a Boolean predicate on the fixed-format output package.
def firstGood {A : Type} (test : Nat → Option A) : Nat → Option A
| 0 => none
| n+1 => match firstGood test n with
           | some a => some a
           | none => test n

theorem firstGood_sound {A : Type} (test : Nat → Option A) (n : Nat) (a : A)
    (h : firstGood test n = some a) :
    ∃ p, p < n ∧ test p = some a := by
  induction n with
  | zero => simp [firstGood] at h
  | succ n ih =>
    cases he : firstGood test n with
    | none => exact ⟨n, by omega, by simpa [firstGood, he] using h⟩
    | some b =>
      have hb : b = a := by simpa [firstGood, he] using h
      subst b
      obtain ⟨p,hp,ht⟩ := ih he
      exact ⟨p,by omega,ht⟩

theorem firstGood_complete {A : Type} (test : Nat → Option A) (n p : Nat) (a : A)
    (hp : p < n) (h : test p = some a) :
    ∃ b, firstGood test n = some b := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases he : firstGood test n with
    | some b => exact ⟨b,by simp [firstGood,he]⟩
    | none =>
      by_cases hpn : p < n
      · obtain ⟨b,hb⟩ := ih hpn
        rw [he] at hb
        simp at hb
      · have ep : p=n := by omega
        subst p
        exact ⟨a,by simp [firstGood, he, h]⟩

def stepRun {S A : Type} (step : S → Sum S A) : Nat → Sum S A → Sum S A
| 0, st => st
| n+1, st => match stepRun step n st with
             | .inl s => step s
             | .inr a => .inr a

theorem runMore {S A : Type} (step : S → Sum S A) (st : Sum S A)
    (n k : Nat) (a : A) (h : stepRun step n st = .inr a) :
    stepRun step (n+k) st = .inr a := by
  induction k with
  | zero => exact h
  | succ k ih => simp [stepRun,ih]

def candidate {E S A : Type} (init : Nat → E → S) (step : Nat → S → Sum S A)
    (valid : E → A → Bool) (e : E) (T p : Nat) : Option A :=
  match stepRun (step p) T (.inl (init p e)) with
  | .inl _ => none
  | .inr a => if valid e a then some a else none

theorem candidateSound {E S A : Type} (init : Nat → E → S)
    (step : Nat → S → Sum S A) (valid : E → A → Bool) (e : E) (T p : Nat) (a : A)
    (h : candidate init step valid e T p = some a) : valid e a = true := by
  cases he : stepRun (step p) T (.inl (init p e)) with
  | inl st => simp [candidate, he] at h
  | inr b =>
    by_cases hv : valid e b = true
    · have hb : b = a := by simpa [candidate,he,hv] using h
      subst b
      exact hv
    · simp [candidate, he, hv] at h

theorem candidateMono {E S A : Type} (init : Nat → E → S)
    (step : Nat → S → Sum S A) (valid : E → A → Bool) (e : E) (T K p : Nat) (a : A)
    (h : candidate init step valid e T p = some a) :
    candidate init step valid e (T+K) p = some a := by
  have hv := candidateSound init step valid e T p a h
  unfold candidate at h
  split at h
  · simp at h
  · next b he =>
    split at h
    · have hb : b = a := Option.some.inj h
      subst b
      unfold candidate
      rw [runMore (step p) _ T K a he]
      simp [hv]
    · simp at h

def scheduler {E S A : Type} (init : Nat → E → S) (step : Nat → S → Sum S A)
    (valid : E → A → Bool) (e : E) (T : Nat) :=
  firstGood (candidate init step valid e T) T

theorem schedulerSound {E S A : Type} (init : Nat → E → S)
    (step : Nat → S → Sum S A) (valid : E → A → Bool) (e : E) (T : Nat) (a : A)
    (h : scheduler init step valid e T = some a) : valid e a = true := by
  obtain ⟨p,_,hp⟩ := firstGood_sound _ _ _ h
  exact candidateSound init step valid e T p a hp

theorem schedulerComplete {E S A : Type} (init : Nat → E → S)
    (step : Nat → S → Sum S A) (valid : E → A → Bool) (e : E) (T p : Nat) (a : A)
    (hp : p < T) (hr : stepRun (step p) T (.inl (init p e)) = .inr a)
    (hv : valid e a = true) :
    ∃ b, scheduler init step valid e T = some b := by
  apply firstGood_complete _ _ p a hp
  simp [candidate,hr,hv]

theorem schedulerMono {E S A : Type} (init : Nat → E → S)
    (step : Nat → S → Sum S A) (valid : E → A → Bool) (e : E) (T K : Nat) (a : A)
    (h : scheduler init step valid e T = some a) :
    ∃ b, scheduler init step valid e (T+K) = some b := by
  obtain ⟨p,hp,ht⟩ := firstGood_sound _ _ _ h
  exact firstGood_complete _ _ p a (by omega) (candidateMono init step valid e T K p a ht)

theorem universalEquivalence {E S A : Type} (init : Nat → E → S)
    (step : Nat → S → Sum S A) (valid : E → A → Bool) (bound : E → Nat)
    (p : Nat) (r : E → A) (hp : ∀ e, p < bound e)
    (hr : ∀ e, stepRun (step p) (bound e) (.inl (init p e)) = .inr (r e))
    (hv : ∀ e, valid e (r e) = true) :
    ∀ e, ∃ a, scheduler init step valid e (bound e) = some a :=
  fun e => schedulerComplete init step valid e _ p (r e) (hp e) (hr e) (hv e)

-- Small-range compression must collide. The reflection principle needed to
-- assert injectivity of a retraction is just the two following steps.
theorem leftInverseInjective {A B : Type} (C : A → B) (D : B → A)
    (h : ∀ a, D (C a) = a) (x y : A) (eq : C x = C y) : x = y := by
  rw [← h x, ← h y, eq]

theorem failOfCollision {A B : Type} (C : A → B) (D : B → A)
    (x y : A) (ne : x ≠ y) (eq : C x = C y) :
    D (C x) ≠ x ∨ D (C y) ≠ y := by
  classical
  by_cases h : D (C x) = x
  · right
    intro k
    apply ne
    rw [← h,← k,eq]
  · exact Or.inl h

#print axioms firstGood_sound
#print axioms firstGood_complete
#print axioms runMore
#print axioms candidateSound
#print axioms candidateMono
#print axioms schedulerSound
#print axioms schedulerComplete
#print axioms schedulerMono
#print axioms universalEquivalence
#print axioms leftInverseInjective
#print axioms failOfCollision
end C1194
