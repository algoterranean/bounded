import SelectorUnion3027
namespace ATG.Layered3035
open ATG.SelectorUnion3027

abbrev Family (X Y : Type) := Nat → X → Y

def LowerAgree {X Y : Type} (k : Nat) (s t : Family X Y) :=
  ∀ i, i < k → ∀ x, s i x = t i x

def Good {X Y : Type} (R : Nat → Family X Y → Graph X Y)
    (G : Nat → Graph X Y) (k : Nat) (s : Family X Y) :=
  (∀ i, i < k → ∀ x, R i s x (s i x)) ∧
  (∀ i, i < k → ∀ x y, G i x y → s i x = y)

def override {X Y : Type} (s : Family X Y) (k : Nat) (f : X → Y) :
    Family X Y := fun i x => if i = k then f x else s i x

-- Actual lower-level certified histories supply the cert hypothesis:
-- any admissible lower choices respecting the existing partial maps replay
-- the stored verifier acceptance. Total is uniform over admissible choices.
theorem extend_prefix {X Y : Type} (R : Nat → Family X Y → Graph X Y)
    (G : Nat → Graph X Y)
    (functional : ∀ i, Functional (G i))
    (stable : ∀ i s t, LowerAgree i s t → ∀ x y, R i s x y ↔ R i t x y)
    (total : ∀ i s, Good R G i s → ∀ x, ∃ y, R i s x y)
    (cert : ∀ i s, Good R G i s → Valid (R i s) (G i))
    (k : Nat) (s : Family X Y) (hs : Good R G k s) :
    ∃ t, Good R G (k+1) t ∧ LowerAgree k s t := by
  obtain ⟨f,hf,he⟩ := selector_extend (R k s) (G k)
    (total k s hs) (cert k s hs) (functional k)
  let t := override s k f
  have hlow : LowerAgree k s t := by
    intro i hi x
    have hn : i ≠ k := Nat.ne_of_lt hi
    simp [t, override, hn]
  refine ⟨t, ⟨?_, ?_⟩, hlow⟩
  · intro i hi x
    have hil : i ≤ k := Nat.le_of_lt_succ hi
    rcases Nat.lt_or_eq_of_le hil with hlt | heq
    · have hl : LowerAgree i s t := by
        intro j hj z
        exact hlow j (Nat.lt_trans hj hlt) z
      have hv := (stable i s t hl x (s i x)).mp (hs.1 i hlt x)
      rw [← hlow i hlt x]
      exact hv
    · subst i
      have hv := (stable k s t hlow x (f x)).mp (hf x)
      simpa [t, override] using hv
  · intro i hi x y hxy
    have hil : i ≤ k := Nat.le_of_lt_succ hi
    rcases Nat.lt_or_eq_of_le hil with hlt | heq
    · rw [← hlow i hlt x]
      exact hs.2 i hlt x y hxy
    · subst i
      simpa [t, override] using he x y hxy

theorem finite_layers {X Y : Type} [Inhabited Y]
    (R : Nat → Family X Y → Graph X Y) (G : Nat → Graph X Y)
    (functional : ∀ i, Functional (G i))
    (stable : ∀ i s t, LowerAgree i s t → ∀ x y, R i s x y ↔ R i t x y)
    (total : ∀ i s, Good R G i s → ∀ x, ∃ y, R i s x y)
    (cert : ∀ i s, Good R G i s → Valid (R i s) (G i)) :
    ∀ k, ∃ s, Good R G k s := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ => default, ⟨?_,?_⟩⟩
    · intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
    · intro i hi
      exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht,_⟩ := extend_prefix R G functional stable total cert k s hs
    exact ⟨t,ht⟩

-- A negative strict demand persists under every coherent extension.
theorem no_possible_mono {P T : Type}
    (Valid : T → Prop) (Compatible : P → T → Prop)
    (Extends : P → P → Prop)
    (mono : ∀ p q t, Extends p q → Compatible q t → Compatible p t)
    (p q : P) (hpq : Extends p q)
    (negative : ¬ ∃ t, Valid t ∧ Compatible p t) :
    ¬ ∃ t, Valid t ∧ Compatible q t := by
  intro h
  obtain ⟨t,hv,hc⟩ := h
  exact negative ⟨t,hv,mono p q t hpq hc⟩

-- Same-ambient strict reflection from the scheduled positive or negative
-- actual transcript obligations, assuming old-table matching in the ambient.
theorem relative_strict_iff {P T : Type}
    (HoldsH HoldsA : Prop) (Valid : T → Prop) (Compatible : P → T → Prop)
    (p : P)
    (up : HoldsH → HoldsA)
    (ambientTrace : HoldsA → ∃ t, Valid t ∧ Compatible p t)
    (settled : HoldsH ∨ ¬ ∃ t, Valid t ∧ Compatible p t) :
    HoldsH ↔ HoldsA := by
  refine ⟨up,?_⟩
  intro ha
  rcases settled with hh|hn
  · exact hh
  · exact False.elim (hn (ambientTrace ha))

-- Finite Boolean agreement transfers once every strict existential atom
-- has been scheduled. No universal quantifier alternation asserted.
inductive BH where
  | atom : Nat → BH
  | neg : BH → BH
  | and : BH → BH → BH
  | or : BH → BH → BH

def evalBH (v : Nat → Prop) : BH → Prop
  | .atom n => v n
  | .neg b => ¬ evalBH v b
  | .and a b => evalBH v a ∧ evalBH v b
  | .or a b => evalBH v a ∨ evalBH v b

theorem bh_reflect (v h : Nat → Prop) (agree : ∀ n, h n ↔ v n) :
    ∀ b, evalBH h b ↔ evalBH v b := by
  intro b
  induction b with
  | atom n => exact agree n
  | neg a ih => exact not_congr ih
  | and a b ia ib => exact and_congr ia ib
  | or a b ia ib => exact or_congr ia ib

#print axioms extend_prefix
#print axioms finite_layers
#print axioms no_possible_mono
#print axioms relative_strict_iff
#print axioms bh_reflect
end ATG.Layered3035
