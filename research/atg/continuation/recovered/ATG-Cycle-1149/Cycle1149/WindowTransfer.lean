import Std
namespace Cycle1149

variable {F W T R : Type}

/-- Open checks for one represented uniform window. -/
structure Window (size : F → Nat) (V : F → W → Prop)
    (Terminal : F → Bool → R → Prop) (b : Nat)
    (dec : F → Bool) (record : F → R) (search : F → W) : Prop where
  trace : ∀ f, size f ≤ b → Terminal f (dec f) (record f)
  noFalseNo : ∀ f w, size f ≤ b → V f w → dec f = true
  noFalseYes : ∀ f, size f ≤ b → dec f = true → V f (search f)

theorem window_correct {size : F → Nat} {V : F → W → Prop}
    {Terminal : F → Bool → R → Prop} {b : Nat}
    {dec : F → Bool} {record : F → R} {search : F → W}
    (h : Window size V Terminal b dec record search)
    (f : F) (hf : size f ≤ b) :
    ∃ v r, Terminal f v r ∧ (v = true ↔ ∃ w, V f w) := by
  refine ⟨dec f,record f,h.trace f hf,?_⟩
  constructor
  · intro hy; exact ⟨search f,h.noFalseYes f hf hy⟩
  · rintro ⟨w,hw⟩; exact h.noFalseNo f w hf hw

theorem cofinal_windows_correct {I : Type} (size : F → Nat)
    (V : F → W → Prop) (Terminal : F → Bool → R → Prop)
    (b : I → Nat) (dec : I → F → Bool) (record : I → F → R) (search : I → F → W)
    (cofinal : ∀ f, ∃ i, size f ≤ b i)
    (h : ∀ i, Window size V Terminal (b i) (dec i) (record i) (search i)) :
    ∀ f, ∃ v r, Terminal f v r ∧ (v = true ↔ ∃ w, V f w) := by
  intro f
  obtain ⟨i,hi⟩ := cofinal f
  exact window_correct (h i) f hi

/-- Terminal-record membership descends under a represented polynomial
size bound, abstracting an initial cut closed under the majorant. -/
theorem bounded_record_transfer (inCut : F → Prop) (recCut : R → Prop)
    (Terminal : F → Bool → R → Prop) (sz : R → Nat)
    (majorant : F → Nat) (good : ∀ f, inCut f → ∃ v r, Terminal f v r ∧ sz r ≤ majorant f)
    (closure : ∀ f r, inCut f → sz r ≤ majorant f → recCut r)
    (f : F) (hf : inCut f) :
    ∃ v r, recCut r ∧ Terminal f v r := by
  obtain ⟨v,r,hr,hb⟩ := good f hf
  exact ⟨v,r,closure f r hf hb,hr⟩

/-- Compactness certificate of a violation cannot coexist with all protected
universal checks. -/
theorem finite_violation_contradiction {P X Y : Type}
    (delta : P → Prop) (gamma : P → X → Prop) (u : Y → Prop)
    (p : P) (hd : delta p) (hg : ∀ x, gamma p x) (hu : ∀ y, u y)
    (refuter : ¬delta p ∨ (∃ x, ¬ gamma p x) ∨ (∃ y, ¬ u y)) : False := by
  rcases refuter with he|he|he
  · exact he hd
  · obtain ⟨x,hx⟩ := he; exact hx (hg x)
  · obtain ⟨y,hy⟩ := he; exact hy (hu y)

/-- A recursive verdict invariant suffices to recover a positive leaf. -/
def walk (yes : List Bool → Bool) (p : List Bool) (n : Nat) : List Bool :=
  match n with
  | 0 => p
  | n+1 => walk yes (p ++ [!(yes (p ++ [false]))]) n

theorem walk_yes (yes : List Bool → Bool) (p : List Bool) (n : Nat)
    (step : ∀ q, q.length < p.length+n →
        yes q = true → yes (q++[false]) = true ∨ yes (q++[true]) = true)
    (h : yes p = true) : yes (walk yes p n) = true := by
  induction n generalizing p with
  | zero => simpa [walk] using h
  | succ n ih =>
    have hs := step p (by omega) h
    simp only [walk]
    apply ih (p ++ [!(yes (p ++ [false]))])
    · intro q hq hy
      apply step q ?_ hy
      simp only [List.length_append, List.length_cons, List.length_nil] at hq
      omega
    · cases hleft : yes (p ++ [false]) with
      | false =>
        have hr := hs.resolve_left (by simp [hleft])
        simpa [hleft] using hr
      | true => simp [hleft]

#print axioms window_correct
#print axioms cofinal_windows_correct
#print axioms bounded_record_transfer
#print axioms finite_violation_contradiction
#print axioms walk_yes
end Cycle1149
