import Std
namespace R2313

theorem resolution_sound (p a b : Prop)
    (h1 : p ∨ a) (h2 : ¬ p ∨ b) : a ∨ b := by
  rcases h1 with hp | ha
  · rcases h2 with hn | hb
    · exact False.elim (hn hp)
    · exact Or.inr hb
  · exact Or.inl ha

theorem mismatch_unit (x y d : Prop)
    (a1 : ¬x ∨ y) (a2 : x ∨ ¬y)
    (b1 : x ∨ y ∨ ¬d) (b2 : ¬x ∨ ¬y ∨ ¬d) : ¬d := by
  have h1 : y ∨ ¬d := by
    have h := resolution_sound x (y ∨ ¬d) y b1 a1
    rcases h with h | h
    · exact h
    · exact Or.inl h
  have h2 : ¬y ∨ ¬d := by
    have h := resolution_sound x (¬y) (¬y ∨ ¬d) a2 b2
    rcases h with h | h
    · exact Or.inl h
    · exact h
  rcases resolution_sound y (¬d) (¬d) h1 h2 with hd | hd
  · exact hd
  · exact hd

theorem chain_step (t d u : Prop) (ht : t) (hd : ¬d)
    (cl : ¬t ∨ d ∨ u) : u := by
  rcases cl with hn | hd' | hu
  · exact False.elim (hn ht)
  · exact False.elim (hd hd')
  · exact hu

theorem chain_end (t d : Prop) (ht : t) (hd : ¬ d)
    (cl : ¬ t ∨ d) : False := by
  rcases cl with hn | hd'
  · exact hn ht
  · exact hd hd'

theorem chain_impossible (t d : Nat → Prop) (n : Nat)
    (start : t 0) (nd : ∀ i, i ≤ n → ¬ d i)
    (chs : ∀ i, i < n → ¬ t i ∨ d i ∨ t (i+1))
    (last : ¬t n ∨ d n) : False := by
  have h : ∀ i, i ≤ n → t i := by
    intro i
    induction i with
    | zero => intro; exact start
    | succ i ih =>
      intro hi
      exact chain_step (t i) (d i) (t (i+1)) (ih (by omega)) (nd i (by omega)) (chs i (by omega))
  exact chain_end (t n) (d n) (h n (by omega)) (nd n (by omega)) last

-- This is the exact fixed first-order equality/congruence formula also available
-- in PV's first-order logic, not a claim of a full bounded-arithmetic formalization.
theorem equality_bit_congruence {W I B : Type} (bit : W → I → B)
    (x y : W) (i : I) (h : x = y) : bit x i = bit y i :=
  congrArg (fun w => bit w i) h

theorem interpolant_forced {X Y : Type} (Eq I : X → X → Prop)
    (B : X → X → Y → Prop)
    (hA : ∀ x y, Eq x y → I x y)
    (hB : ∀ x y s, B x y s → ¬I x y)
    (complete : ∀ x y, ¬ Eq x y → ∃ s, B x y s)
    (x y : X) : I x y ↔ Eq x y := by
  classical
  constructor
  · intro h
    by_cases e : Eq x y
    · exact e
    · obtain ⟨s,hs⟩ := complete x y e
      exact False.elim (hB x y s hs h)
  · exact hA x y

theorem core_required {J W : Type} (fails : J → W → Prop)
    (chosen : J → Prop) (w : J → W)
    (hit : ∀ j, ∃ k, chosen k ∧ fails k (w j))
    (only : ∀ j k, fails k (w j) → k = j) :
    ∀ j, chosen j := by
  intro j
  obtain ⟨k,hk,hf⟩ := hit j
  exact only j k hf ▸ hk

theorem eq_local_factor (x y : Bool) :
    (1 : Int) - (if x then 1 else 0) - (if y then 1 else 0)
      + 2 * (if x then 1 else 0) * (if y then 1 else 0)
    = (if x = y then 1 else 0) := by
  cases x <;> cases y <;> decide

#print axioms resolution_sound
#print axioms mismatch_unit
#print axioms chain_step
#print axioms chain_end
#print axioms chain_impossible
#print axioms equality_bit_congruence
#print axioms interpolant_forced
#print axioms core_required
#print axioms eq_local_factor
end R2313
