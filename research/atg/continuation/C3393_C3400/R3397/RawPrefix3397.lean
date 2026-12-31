import Std
namespace RawPrefix3397

variable {P K Z W : Type}

def narrow [DecidableEq K] (ps : List P) (key : P → K) (k : K) : List P :=
  ps.filter (fun p => key p == k)

theorem narrow_nonempty [DecidableEq K] {ps : List P} {key : P → K} {k : K}
    (h : k ∈ ps.map key) : narrow ps key k ≠ [] := by
  obtain ⟨p, hp, he⟩ := List.mem_map.mp h
  have hmem : p ∈ narrow ps key k := by
    simp [narrow, hp, he]
  intro hn
  simp [hn] at hmem

theorem narrow_preserves [DecidableEq K] {ps : List P} {key : P → K} {k : K} {p : P}
    (h : p ∈ narrow ps key k) : p ∈ ps ∧ key p = k := by
  simpa [narrow] using h

def matched [DecidableEq K] : List (P → K) → List K → P → Prop
  | f::fs, k::ks, p => f p = k ∧ matched fs ks p
  | [], [], _ => True
  | _, _, _ => False

def select [DecidableEq K] : List (P → K) → List K → List P → List P
  | f::fs, k::ks, ps => select fs ks (narrow ps f k)
  | [], [], ps => ps
  | _, _, _ => []

theorem selected_coherent [DecidableEq K] (fs : List (P → K)) (ks : List K) {ps : List P} {p : P}
    (h : p ∈ select fs ks ps) : p ∈ ps ∧ matched fs ks p := by
  induction fs generalizing ks ps with
  | nil =>
    cases ks with
    | nil => exact ⟨h, trivial⟩
    | cons k ks => simp [select] at h
  | cons f fs ih =>
    cases ks with
    | nil => simp [select] at h
    | cons k ks =>
      obtain ⟨hm, hc⟩ := ih ks (ps := narrow ps f k) h
      obtain ⟨hp, hk⟩ := narrow_preserves hm
      exact ⟨hp, hk, hc⟩

/-- On the chosen raw key, an ambient-correct signed response needs no
condition on the submitted challenge for YES; all challenges fail Val
for NO. This is a semantic interface, not the native parser theorem. -/
theorem sign_independent {Val : W → Prop} {yes : Bool}
    (correct : (yes=true ↔ ∃ w, Val w))
    (a : W) (ha : yes=true → Val a) (w : W) :
    if yes then Val a else ¬Val w := by
  cases yes with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hv
    exact Bool.false_ne_true (correct.mpr ⟨w,hv⟩)
  | true => exact ha rfl

#print axioms narrow_nonempty
#print axioms narrow_preserves
#print axioms selected_coherent
#print axioms sign_independent
end RawPrefix3397
