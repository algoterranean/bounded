import Std
namespace C1196

def indicator (b : Bool) : Nat := if b then 1 else 0

def predict (previous expected fallback : Bool) : Bool :=
  if previous then expected else fallback

theorem pairAgreement (previous expected hidden : Bool) :
    indicator (predict previous expected false == hidden) +
      indicator (predict previous expected true == hidden) =
    1 - indicator previous + 2 * indicator (previous && (expected == hidden)) := by
  cases previous <;> cases expected <;> cases hidden <;> decide

def count {A : Type} (xs : List A) (p : A → Bool) : Nat :=
  (xs.map (fun x => indicator (p x))).sum

theorem countLe {A : Type} (xs : List A) (p : A → Bool) :
    count xs p ≤ xs.length := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    change indicator (p a) + count xs p ≤ xs.length + 1
    cases h : p a <;> simp [indicator] <;> omega

theorem sumAgreement {A : Type} (xs : List A)
    (p s h : A → Bool) :
    count xs (fun x => predict (p x) (s x) false == h x) +
      count xs (fun x => predict (p x) (s x) true == h x) +
      count xs p =
    xs.length + 2 * count xs (fun x => p x && (s x == h x)) := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    have ha := pairAgreement (p a) (s a) (h a)
    have hp : indicator (p a) ≤ 1 := by
      cases h : p a <;> simp [indicator]
    simp only [count,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

-- Each complementary predictor pair gives the same desired bit on the
-- previous-agreement event and opposite guesses off it.
theorem densityStep {A : Type} (xs : List A) (p s h : A → Bool) (err : Nat)
    (h0 : xs.length ≤ 2*(count xs (fun x => predict (p x) (s x) false == h x)+err))
    (h1 : xs.length ≤ 2*(count xs (fun x => predict (p x) (s x) true == h x)+err)) :
    count xs p ≤ 2*count xs (fun x => p x && (s x == h x)) + 2*err := by
  have hs := sumAgreement xs p s h
  omega

theorem iterateDensity (P : Nat → Nat) (err : Nat)
    (step : ∀ i, P i ≤ 2*P (i+1)+2*err) (k : Nat) :
    P 0 + 2*err ≤ 2^k*(P k+2*err) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : P k+2*err ≤ 2*(P (k+1)+2*err) := by
      have h := step k
      omega
    have hm := Nat.mul_le_mul_left (2^k) hs
    rw [Nat.pow_succ]
    have eq : 2^k*(2*(P (k+1)+2*err)) =
        (2^k*2)*(P (k+1)+2*err) := by rw [Nat.mul_assoc]
    exact Nat.le_trans ih (eq ▸ hm)

theorem positiveStage (P : Nat → Nat) (err k : Nat)
    (step : ∀ i, P i ≤ 2*P (i+1)+2*err)
    (small : 2^k*(2*err) < P 0) : 0 < P k := by
  have h := iterateDensity P err step k
  by_cases hz : P k=0
  · rw [hz,Nat.zero_add] at h
    omega
  · omega

-- Prefix causality at abstract query/record level: later labels not used.
def transcript {X F R : Type} (q : X → List R → F)
    (record : X → F → Bool → R) (x : X) (bits : Nat → Bool) :
    Nat → List R
| 0 => []
| i+1 => let prev := transcript q record x bits i
         prev ++ [record x (q x prev) (bits i)]

theorem transcriptPrefix {X F R : Type} (q : X → List R → F)
    (record : X → F → Bool → R) (x : X)
    (a b : Nat → Bool) (n : Nat) (same : ∀ i, i < n → a i=b i) :
    transcript q record x a n = transcript q record x b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp := ih (fun i hi => same i (by omega))
    simp [transcript,hp,same n (by omega)]

def labelFor {F : Type} [DecidableEq F] (pairs : List (F × Bool)) (f : F) : Bool :=
  match pairs with
  | [] => false
  | (g,b)::rest => if g=f then b else labelFor rest f

theorem repeatedLabelTruth {F : Type} [DecidableEq F]
    (pairs : List (F × Bool)) (truth : F → Bool) (f : F)
    (all : ∀ p, p ∈ pairs → p.2 = truth p.1)
    (seen : ∃ b, (f,b) ∈ pairs) :
    labelFor pairs f = truth f := by
  induction pairs with
  | nil => obtain ⟨b,hb⟩ := seen; simp at hb
  | cons a rest ih =>
    obtain ⟨g,b⟩ := a
    by_cases h : g=f
    · subst g
      have hb := all (f,b) (by simp)
      simpa [labelFor] using hb
    · simp [labelFor,h]
      apply ih (fun p hp => all p (by simp [hp]))
      obtain ⟨c,hc⟩ := seen
      refine ⟨c,?_⟩
      rcases List.mem_cons.mp hc with he | hr
      · exact False.elim (h (congrArg Prod.fst he).symm)
      · exact hr

#print axioms pairAgreement
#print axioms countLe
#print axioms sumAgreement
#print axioms densityStep
#print axioms iterateDensity
#print axioms positiveStage
#print axioms transcriptPrefix
#print axioms repeatedLabelTruth
end C1196
