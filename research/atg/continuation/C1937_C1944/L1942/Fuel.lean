import Std
namespace L1942

/-- Complete enumeration and a sound verifier convert bounded negative
    certificates into an exact two-sided decision. -/
theorem enum_decision {F Z W : Type} (Val : F → W → Prop)
    (Accept : F → Z → Prop) (Bound : Z → Prop)
    (E : List Z) (covers : ∀ z, Bound z → z ∈ E)
    (hs : ∀ f z w, Accept f z → ¬ Val f w)
    (hc : ∀ f, (∀ w, ¬ Val f w) → ∃ z, Bound z ∧ Accept f z)
    (f : F) : (∃ z, z ∈ E ∧ Accept f z) ↔ (∀ w, ¬ Val f w) := by
  constructor
  · intro h w hw
    rcases h with ⟨z,_,hz⟩
    exact hs f z w hz hw
  · intro h
    rcases hc f h with ⟨z,hb,hz⟩
    exact ⟨z,covers z hb,hz⟩

/-- If every sequence is explicitly tested, the whole elapsed count pays
    at least one unit per distinct enumerated sequence. -/
theorem explicit_floor (choices elapsed history : Nat)
    (each : choices ≤ elapsed) (rows : elapsed ≤ history) :
    choices ≤ history := Nat.le_trans each rows

/-- A complete exhaustive fuel search exposing an ambient accepted token
    on a known positive literal contradicts inherited safety. -/
theorem unsafe_search {A F Z W : Type} (Val : F → W → Prop)
    (Accept : F → Z → Prop) (Fuel : A → Prop) (search : F → A → Z)
    (f : F) (w : W) (hw : Val f w)
    (guarantee : ∀ a, Fuel a → Accept f (search f a))
    (safe : ∀ z, Accept f z → ¬ Val f w) :
    ¬ ∃ a, Fuel a := by
  intro h
  rcases h with ⟨a,ha⟩
  exact safe _ (guarantee a ha) hw

/-- Polynomial overhead in a represented fixed carrier and input base can be
    absorbed into a single exponent. -/
theorem overhead (b L K : Nat) (hb : 2 ≤ b) (hL : 2 ≤ L) :
    (L+b)^K ≤ (L*b)^K := by
  apply Nat.pow_le_pow_left
  rcases Nat.le_total L b with h|h
  · have hmul : 2*b ≤ L*b := Nat.mul_le_mul_right b hL
    omega
  · have hmul : L*2 ≤ L*b := Nat.mul_le_mul_left L hb
    omega

/-- If every legal accepting path projects to a valid accepted guess,
    no arbitrary uncapped history can evade the token safety. -/
theorem projecting_safety {F H Z W : Type} (Path : F → H → Prop)
    (Acc : F → Z → Prop) (Val : F → W → Prop) (extract : H → Z)
    (proj : ∀ f h, Path f h → Acc f (extract h))
    (safe : ∀ f z w, Acc f z → ¬ Val f w) :
    ∀ f h w, Path f h → ¬ Val f w :=
  fun f h _ hp => safe _ _ _ (proj f h hp)

#print axioms enum_decision
#print axioms explicit_floor
#print axioms unsafe_search
#print axioms overhead
#print axioms projecting_safety
end L1942
