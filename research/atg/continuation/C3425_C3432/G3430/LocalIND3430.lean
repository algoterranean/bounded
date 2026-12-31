import Std.Tactic
namespace LocalIND3430

-- Uniform physical cap + replay gives existential truth, without choosing
-- one polynomial-time witness for the unbounded original D.
theorem signedCommonCap {W Z : Type} (Val : W → Prop) (Q : W → Z → Prop)
    (s : Bool) (dummy : W)
    (ht : ∀ w, ∃ z, Q w z)
    (hy : ∀ w z, Q w z → s=true → ∃ v, Val v)
    (hn : ∀ w z, Q w z → s=false → ¬Val w) :
    s=true ↔ ∃ w, Val w := by
  constructor
  · intro hs
    obtain ⟨z,hz⟩:=ht dummy
    exact hy dummy z hz hs
  · rintro ⟨w,hw⟩
    obtain ⟨z,hz⟩:=ht w
    cases hs:s
    · exact False.elim ((hn w z hz hs) hw)
    · rfl

-- A second cap is permitted to depend on the entire first chosen parameter;
-- nothing asserts that the same bound or code evaluates both levels.
theorem nestedExists {X Y C D : Type} (Box : X → Prop) (Bound : X → Y → Prop)
    (R : X → Y → Prop) (Inner : C → X → Y → Prop) (Outer : D → X → Prop)
    (hi : ∃ c, ∀ x, Box x → ∀ y, Bound x y → (R x y ↔ Inner c x y))
    (ho : ∀ c, ∃ d, ∀ x, Box x → ((∃ y, Bound x y ∧ Inner c x y) ↔ Outer d x)) :
    ∃ c : C, ∃ d : D, ∀ x, Box x → ((∃ y, Bound x y ∧ R x y) ↔ Outer d x) := by
  obtain ⟨c,hc⟩:=hi
  obtain ⟨d,hd⟩:=ho c
  refine ⟨c,d,fun x hx=>?_⟩
  rw [←hd x hx]
  constructor
  · rintro ⟨y,hy,hr⟩
    exact ⟨y,hy,(hc x hx y hy).mp hr⟩
  · rintro ⟨y,hy,hi⟩
    exact ⟨y,hy,(hc x hx y hy).mpr hi⟩

theorem nestedAll {X Y C D : Type} (Box : X → Prop) (Bound : X → Y → Prop)
    (R : X → Y → Prop) (Inner : C → X → Y → Prop) (Outer : D → X → Prop)
    (hi : ∃ c, ∀ x, Box x → ∀ y, Bound x y → (R x y ↔ Inner c x y))
    (ho : ∀ c, ∃ d, ∀ x, Box x → ((∀ y, Bound x y → Inner c x y) ↔ Outer d x)) :
    ∃ c : C, ∃ d : D, ∀ x, Box x → ((∀ y, Bound x y → R x y) ↔ Outer d x) := by
  obtain ⟨c,hc⟩:=hi
  obtain ⟨d,hd⟩:=ho c
  refine ⟨c,d,fun x hx=>?_⟩
  rw [←hd x hx]
  constructor
  · intro hr y hy
    exact (hc x hx y hy).mp (hr y hy)
  · intro hi y hy
    exact (hc x hx y hy).mpr (hi y hy)

-- The only induction invoked is this explicit single instance for the
-- open local predicate (Bound x -> b x=true), with fixed cap parameters.
theorem guardedInd {X : Type} (zero a : X) (next : X → X)
    (Bound R : X → Prop) (b : X → Bool)
    (ha : Bound a) (hpred : ∀ x, Bound (next x) → Bound x)
    (hEq : ∀ x, Bound x → (R x ↔ b x=true))
    (h0 : R zero) (hstep : ∀ x, R x → R (next x))
    (openInd : (Bound zero→b zero=true) →
      (∀ x, (Bound x→b x=true) → (Bound (next x)→b (next x)=true)) →
      ∀ x, Bound x → b x=true) :
    R a := by
  apply (hEq a ha).mpr
  apply openInd
  · intro hz
    exact (hEq zero hz).mp h0
  · intro x hx hn
    have hp:=hpred x hn
    exact (hEq (next x) hn).mp (hstep x ((hEq x hp).mpr (hx hp)))
  · exact ha

#print axioms signedCommonCap
#print axioms nestedExists
#print axioms nestedAll
#print axioms guardedInd
end LocalIND3430
