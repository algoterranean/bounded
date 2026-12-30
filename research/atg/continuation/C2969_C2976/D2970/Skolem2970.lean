import Std
namespace ATG.Skolem2970

-- Universal-open defining clauses for a bounded existential truth
-- predicate: selection on true, exclusion on false. No arithmetic
-- induction or unbounded search needed to recover bounded semantics.
theorem bounded_exists (B : α → Prop) (R : α → Prop)
    (v : Bool) (w : α)
    (yes : v=true → B w ∧ R w)
    (no : ∀ y, B y → v=false → ¬R y) :
    v=true ↔ ∃ y, B y ∧ R y := by
  constructor
  · intro h; exact ⟨w,yes h⟩
  · intro h
    obtain ⟨y,hy,hR⟩ := h
    cases hv : v
    · exact False.elim (no y hy hv hR)
    · rfl

theorem bounded_forall (B : α → Prop) (R : α → Prop)
    (v : Bool) (w : α)
    (yes : ∀ y, B y → v=true → R y)
    (no : v=false → B w ∧ ¬R w) :
    v=true ↔ ∀ y, B y → R y := by
  constructor
  · intro h y hy; exact yes y hy h
  · intro h
    cases hv : v
    · obtain ⟨hb,hr⟩ := no hv
      exact False.elim (hr (h w hb))
    · rfl

-- Function expansion by unique bounded graph: actual witness and
-- uniqueness imply any two interpretations agree pointwise.
theorem function_unique (G : α → β → Prop) (f g : α → β)
    (hf : ∀ x, G x (f x)) (hg : ∀ x, G x (g x))
    (single : ∀ x y z, G x y → G x z → y=z) :
    ∀ x, f x=g x := fun x => single x (f x) (g x) (hf x) (hg x)

-- A two-round literal universal-open winning disjunction need only
-- hold for coherent full query replies. Repeated query reuses old
-- actual reply, not an independently chosen certificate.
theorem coherent_refutes {X Z : Type} [DecidableEq X]
    (Q : X → Z → Prop) (first : X) (next : Z → X)
    (win : ∀ z₁ z₂, (next z₁=first → z₂=z₁) →
       ¬Q first z₁ ∨ ¬Q (next z₁) z₂) :
    ¬∀ x, ∃ z, Q x z := by
  intro all
  obtain ⟨z₁,h₁⟩ := all first
  by_cases h : next z₁=first
  · have hh := win z₁ z₁ (fun _ => rfl)
    exact hh.elim (fun f => f h₁) (fun f => f (h.symm ▸ h₁))
  · obtain ⟨z₂,h₂⟩ := all (next z₁)
    have hh := win z₁ z₂ (fun he => False.elim (h he))
    exact hh.elim (fun f => f h₁) (fun f => f h₂)

-- An additive-gap grid test need not be monotone within its margin;
-- the maximal accepted grid point lies near true threshold.
-- Integers scaled to units of grid spacing, gap one.
theorem grid_margin (actual top max : Nat)
    (hA : actual≤max) (_hT : top≤max)
    (accepted : Nat → Prop)
    (hTop : accepted top)
    (maximal : ∀ t, t≤max → accepted t → t≤top)
    (low : ∀ t, t+1≤actual → accepted t)
    (high : ∀ t, actual+1<t → ¬accepted t) :
    actual≤top+1 ∧ top≤actual+1 := by
  constructor
  · by_cases ha : actual=0
    · omega
    · have h := maximal (actual-1) (by omega) (low _ (by omega))
      omega
  · by_cases hh : actual+1<top
    · exact False.elim (high top hh hTop)
    · omega

#print axioms bounded_exists
#print axioms bounded_forall
#print axioms function_unique
#print axioms coherent_refutes
#print axioms grid_margin
end ATG.Skolem2970
