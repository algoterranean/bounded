import Lean
namespace RobustAnchor1116

/-- A diagonal stage defeats k² log-length bits, hence every fixed
multiple of the slower k log-length budget once c ≤ k. -/
theorem slow_budget (c k L : Nat) (hc : c ≤ k) :
    c*(k*L) ≤ k*k*L := by
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right L (Nat.mul_le_mul_right k hc)

/-- The length needed by a prefix-delimited pair of hints:
unary delimiter for the first plus payload and the remaining payload. -/
def pack (v w : List Bool) : List Bool :=
  List.replicate v.length true ++ [false] ++ v ++ w

theorem pack_length (v w : List Bool) :
    (pack v w).length = 2*v.length+1+w.length := by
  simp [pack]; omega

theorem pack_budget (v w : List Bool) (b c d : Nat) (hb : 0<b)
    (hv : v.length≤c*b) (hw : w.length≤d*b) :
    (pack v w).length ≤ (2*c+d+1)*b := by
  rw [pack_length, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  omega

/-- If a reduction supplies a witness for an old protected key using
some bounded hint, a robust old key cannot simultaneously have such a
source witness in the enlarged parameter interpretation. -/
theorem helped_compatibility {W H : Type} (source target : W → Prop)
    (within : H → Prop) (transform : W → H → W)
    (reduction : ∀ w, source w → ∃ h, within h ∧ target (transform w h))
    (robust : ∀ w h, source w → within h → ¬target (transform w h)) :
    ¬∃ w, source w := by
  intro h
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv,ht⟩ := reduction w hw
  exact robust w v hw hv ht

/-- Finite failed omission tests force an existential helped portfolio.
This is the propositional core of the extension obstruction. -/
theorem finite_obstruction {W H : Type} (F A : W → Prop)
    (within : H → Prop) (portfolio : List (W → H → W))
    (noextension : ¬ ∃ w, F w ∧
      ∀ D ∈ portfolio, ∀ h, within h → ¬ A (D w h)) :
    ∀ w, F w → ∃ D ∈ portfolio, ∃ h, within h ∧ A (D w h) := by
  classical
  intro w hw
  by_cases h : ∃ D ∈ portfolio, ∃ h, within h ∧ A (D w h)
  · exact h
  · exact False.elim (noextension ⟨w, hw, by
      intro D hD v hv ha
      exact h ⟨D,hD,v,hv,ha⟩⟩)

/-- A polynomially enumerable parameter list preserves any old relation
with verifiable witnesses: a new decoded witness can be found by a
finite verifier scan. Complexity of the list is an external hypothesis. -/
theorem polynomial_list_preserves {Z W : Type} (candidates : List Z)
    (decoder : Z → W) (valid : W → Prop) (chosen : Z)
    (hc : chosen ∈ candidates) (hv : valid (decoder chosen)) :
    ∃ z ∈ candidates, valid (decoder z) := by
  exact ⟨chosen,hc,hv⟩

def hintCost : List (List Bool) → Nat
  | [] => 0
  | v::vs => 2*v.length+1+hintCost vs

def packedHints : List (List Bool) → List Bool
  | [] => []
  | v::vs => pack v (packedHints vs)

theorem packed_hints_length (vs : List (List Bool)) :
    (packedHints vs).length = hintCost vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [packedHints, hintCost, pack_length, ih]

theorem packed_hints_budget (vs : List (List Bool)) (b c : Nat)
    (hb : 0<b) (h : ∀ v ∈ vs, v.length≤c*b) :
    hintCost vs≤ vs.length*((2*c+1)*b) := by
  induction vs with
  | nil => simp [hintCost]
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht := ih (fun w hw => h w (by simp [hw]))
    have hv' : 2*v.length+1 ≤ (2*c+1)*b := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    change 2*v.length+1+hintCost vs ≤ (vs.length+1)*((2*c+1)*b)
    rw [Nat.add_mul, Nat.one_mul]
    calc
      2*v.length+1+hintCost vs ≤ ((2*c+1)*b)+vs.length*((2*c+1)*b) :=
        Nat.add_le_add hv' ht
      _ = _ := Nat.add_comm _ _

/-- Low-information adding of a parameter preserves robust negativity:
the added word and extra hint are paired and simulated by the old
decoder, provided the paired information is within its protected budget. -/
theorem robust_parameter_preservation {W : Type} (A : W → Prop)
    (decoder : List Bool → List Bool → W)
    (oldDecoder : List Bool → W) (b c d : Nat) (hb : 0<b)
    (sim : ∀ z h, oldDecoder (pack z h) = decoder z h)
    (old : ∀ v, v.length≤(2*c+d+1)*b → ¬A (oldDecoder v))
    (z h : List Bool) (hz : z.length≤c*b) (hh : h.length≤d*b) :
    ¬A (decoder z h) := by
  rw [← sim]
  exact old _ (pack_budget z h b c d hb hz hh)

#print axioms slow_budget
#print axioms pack_length
#print axioms pack_budget
#print axioms helped_compatibility
#print axioms finite_obstruction
#print axioms polynomial_list_preserves
#print axioms packed_hints_length
#print axioms packed_hints_budget
#print axioms robust_parameter_preservation
end RobustAnchor1116
