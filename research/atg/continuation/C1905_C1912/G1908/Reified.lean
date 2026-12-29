import Std
namespace G1908

inductive Demand (W C : Type) where
 | neg (c : C)
 | min (w : W) (c : C)

def Accept {W C : Type} (Val : W → Prop) (Neg : C → Prop)
    (LessNeg : W → C → Prop) : Demand W C → Prop
 | .neg c => Neg c
 | .min w c => Val w ∧ LessNeg w c

/-- Safety makes polarities and candidate minima unique; represented
canonical signature-pair uniqueness then fixes the entire demand. -/
theorem demand_unique {W C : Type}
    (Val : W → Prop) (Neg : C → Prop) (LessNeg : W → C → Prop)
    (lt : W → W → Prop)
    (total : ∀ a b, a = b ∨ lt a b ∨ lt b a)
    (safeN : ∀ c, Neg c → ∀ w, ¬ Val w)
    (safeL : ∀ w c, LessNeg w c → ∀ z, Val z → ¬ lt z w)
    (uniqN : ∀ a b, Neg a → Neg b → a = b)
    (uniqL : ∀ w a b, LessNeg w a → LessNeg w b → a = b)
    (d e : Demand W C) (hd : Accept Val Neg LessNeg d)
    (he : Accept Val Neg LessNeg e) : d = e := by
  cases d with
  | neg c =>
    cases e with
    | neg c' => exact congrArg Demand.neg (uniqN c c' hd he)
    | min w c' => exact False.elim (safeN c hd w he.1)
  | min w c =>
    cases e with
    | neg c' => exact False.elim (safeN c' he w hd.1)
    | min w' c' =>
      have h : w = w' := by
        rcases total w w' with h | h | h
        · exact h
        · exact False.elim (safeL w' c' he.2 w hd.1 h)
        · exact False.elim (safeL w c hd.2 w' he.1 h)
      subst w'
      exact congrArg (Demand.min w) (uniqL w c c' hd.2 he.2)

/-- A canonical actual verifying reification witness has exactly the
accepted demand as its decoded field. -/
theorem reification_unique {R D : Type} (valR : R → Prop)
    (accD : D → Prop) (decode : R → D) (build : D → R)
    (sound : ∀ w, valR w → accD (decode w))
    (canonical : ∀ w, valR w → build (decode w) = w)
    (uniq : ∀ x y, accD x → accD y → x = y)
    (u v : R) (hu : valR u) (hv : valR v) : u = v := by
  rw [← canonical u hu, ← canonical v hv, uniq _ _ (sound u hu) (sound v hv)]

/-- All larger comparison bounds in a protected family are genuinely
positive via the old known smaller witness. -/
theorem larger_comparator_positive {W C : Type}
    (Val : W → Prop) (lt : W → W → Prop) (ValLess : W → C → Prop)
    (lift : ∀ w u, Val w → lt w u → ∃ c, ValLess u c)
    (w : W) (hw : Val w) : ∀ u, lt w u → ∃ c, ValLess u c :=
  fun u h => lift w u hw h

/-- Memoized signature uniqueness implies alternate pair on same
exact message is genuinely new. -/
theorem new_pair {F S : Type} (msg : F) (old alt : S)
    (log : List (F × S))
    (memo : ∀ x ∈ log, x.1 = msg → x.2 = old)
    (different : alt ≠ old) : (msg,alt) ∉ log := by
  intro h
  exact different (memo (msg,alt) h rfl)

#print axioms demand_unique
#print axioms reification_unique
#print axioms larger_comparator_positive
#print axioms new_pair
end G1908
