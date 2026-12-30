import Std
namespace L2222

def neutral (chart : Bool) : Nat := if chart then 1 else 0
def full (chart valid : Bool) : Nat := if chart then (if valid then 4 else 2) else 0

-- Integer compensation is exact for the same BASELINE chart, regardless
-- of its nonlinear dependence on actual row/column records.
theorem compensated_count (chart valid : Bool) :
    full chart valid = 2 * neutral chart + 2 * neutral (chart && valid) := by
  cases chart <;> cases valid <;> decide

theorem compensated_support (chart valid : Bool) :
    (full chart valid + 4 - 2 * neutral chart) % 4 ≠ 0 ↔
      chart = true ∧ valid = true := by
  cases chart <;> cases valid <;> decide

-- If charting uses inconsistent varying witnesses, compensation can
-- produce a false-positive support at an actually invalid pair.
theorem varying_chart_failure : (1 + 4 - 2 * 0 : Nat) % 4 ≠ 0 := by decide

theorem valid_count_zero (chart : Bool) : full chart true % 4 = 0 := by
  cases chart <;> decide

-- Any sound row-only neutral set (in particular affine coset)
-- containing the value of even one omitted invalid pair also contains
-- every valid conditioned full count. Compensation is not redundant.
theorem conditioned_coset_obstruction (neutralSet : Nat → Prop)
    (invalid : neutralSet (full false false % 4)) (chart : Bool) :
    neutralSet (full chart true % 4) := by
  rw [valid_count_zero]
  exact invalid

-- Union graph is on actual row/witness identities, not chart-index copies;
-- deleting one endpoint removes the same bad star in every chart.
theorem shared_cover {A R C : Type} (bad : A → R → C → Prop)
    (removedR : R → Prop) (removedC : C → Prop)
    (cover : ∀ r c, (∃ a, bad a r c) → removedR r ∨ removedC c)
    (a : A) (r : R) (c : C)
    (hr : ¬removedR r) (hc : ¬removedC c) : ¬bad a r c := by
  intro hb
  exact (cover r c ⟨a,hb⟩).elim hr hc

-- The chart-specific repaired advice need only cover the rows hit by
-- that chart, with literal validity/true exceptions as its soundness.
theorem union_chart_advice {A R : Type} (sat : R → Prop)
    (hit accept : A → R → Prop) (selected : List A)
    (sound : ∀ a r, accept a r → sat r)
    (repair : ∀ a r, hit a r → accept a r)
    (covered : ∀ r, sat r → ∃ a ∈ selected, hit a r) (r : R) :
    (∃ a ∈ selected, accept a r) ↔ sat r := by
  constructor
  · rintro ⟨a,_,h⟩; exact sound a r h
  · intro h
    obtain ⟨a,ha,hh⟩ := covered r h
    exact ⟨a,ha,repair a r hh⟩

-- Elementary probability arithmetic after a weighted finite Markov
-- estimate: a good hit fraction ≥δ/2 survives discarding expensive
-- charts, if the discarded probability ≤δ/2. Use integer mass units.
theorem hit_mass_after_cut (hit removed retained threshold : Nat)
    (hcover : 2*threshold ≤ hit) (hremove : removed ≤ threshold)
    (hsplit : hit ≤ retained + removed) : threshold ≤ retained := by omega

-- Coefficient subtraction combines both actual factorizations. Neither
-- baseline nor mixed dependence is implicitly width-zero.
def Factor (R C : Type) := (R → Int) × (C → Int)

def evalFactors {R C : Type} (r : R) (c : C) : List (Factor R C) → Int
  | [] => 0
  | f::fs => f.1 r * f.2 c + evalFactors r c fs

def scaleFactors {R C : Type} (k : Int) : List (Factor R C) → List (Factor R C)
  | [] => []
  | f::fs => ((fun r => k*f.1 r), f.2)::scaleFactors k fs

theorem eval_append {R C : Type} (r : R) (c : C) (F G : List (Factor R C)) :
    evalFactors r c (F++G) = evalFactors r c F + evalFactors r c G := by
  induction F with
  | nil => simp [evalFactors]
  | cons f fs ih => simp [evalFactors,ih,Int.add_assoc]

theorem eval_scale {R C : Type} (r : R) (c : C) (k : Int) (G : List (Factor R C)) :
    evalFactors r c (scaleFactors k G) = k * evalFactors r c G := by
  induction G with
  | nil => simp [evalFactors,scaleFactors]
  | cons f fs ih =>
    simp [evalFactors,scaleFactors,ih,Int.mul_add,Int.mul_assoc]

theorem difference_factor {R C : Type} (F G : List (Factor R C)) (r : R) (c : C) :
    evalFactors r c F - 2*evalFactors r c G =
    evalFactors r c (F ++ scaleFactors (-2) G) := by
  rw [eval_append,eval_scale]
  omega

#print axioms compensated_count
#print axioms compensated_support
#print axioms varying_chart_failure
#print axioms valid_count_zero
#print axioms conditioned_coset_obstruction
#print axioms shared_cover
#print axioms union_chart_advice
#print axioms hit_mass_after_cut
#print axioms eval_append
#print axioms eval_scale
#print axioms difference_factor
end L2222
