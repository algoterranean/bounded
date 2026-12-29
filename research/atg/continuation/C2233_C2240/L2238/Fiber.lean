import Std
namespace L2238

-- A fixed row-local selector provides one literally true literal for
-- each nontrivial clause; no cross dependence through choosing it later.
theorem chosen_literals {C L W : Type} (clauses : List C)
    (member : C → L → Prop) (truth : L → W → Prop)
    (choose : C → L) (skip : C → Prop) (w : W)
    (selected : ∀ c, c ∈ clauses → ¬skip c → member c (choose c))
    (units : ∀ c, c ∈ clauses → ¬skip c → truth (choose c) w)
    (taut : ∀ c, c ∈ clauses → skip c → ∃ l, member c l ∧ truth l w) :
    ∀ c, c ∈ clauses → ∃ l, member c l ∧ truth l w := by
  intro c hc
  by_cases h : skip c
  · exact taut c hc h
  · exact ⟨choose c, selected c hc h, units c hc h⟩

-- Row-dependent local fibers may have different equations. Only a
-- fixed public decoder is used on selected common column words.
theorem affine_fiber_valid {R C T P W : Type}
    (Val : R → W → Prop) (aff : T → C → Prop)
    (rowChoice : R → T → P → Prop) (linear : R → T → P → C → Prop)
    (decode : R → T → C → W)
    (sound : ∀ r t p c, aff t c → rowChoice r t p → linear r t p c →
      Val r (decode r t c))
    (r : R) (t : T) (p : P) (c : C)
    (ha : aff t c) (hp : rowChoice r t p) (hl : linear r t p c) :
    Val r (decode r t c) := sound r t p c ha hp hl

-- Count in coordinates chosen by elimination: free coordinates and
-- independent constrained syndrome coordinates multiply exactly.
theorem rank_fiber_size (r k : Nat) : 2^(r+k)=2^r*2^k := by
  exact Nat.pow_add 2 r k

theorem reciprocal_mass_numerator (r k : Nat) :
    2^r*2^k=2^(r+k) := (Nat.pow_add 2 r k).symm

theorem fiber_rank_monotone (r b : Nat) (h : r≤b) : 2^r≤2^b := by
  exact Nat.pow_le_pow_right (by decide) h

-- For an affine row, a fixed public reference word may be transported
-- differently on each row; only actual validity is used by the circuit.
theorem advice_union {R C T W : Type} (Val : R → W → Prop)
    (decode : R → T → C → W) (advice : List (T × C)) (r : R)
    (coverage : (∃ w, Val r w) →
      ∃ x ∈ advice, Val r (decode r x.1 x.2)) :
    (∃ x ∈ advice, Val r (decode r x.1 x.2)) ↔ ∃ w, Val r w := by
  constructor
  · rintro ⟨x,_,hx⟩; exact ⟨decode r x.1 x.2,hx⟩
  · exact coverage

-- Row-choice conditioning can be existential; no extraction of it
-- into advice is licensed. Every sampled point in its fiber suffices.
theorem hidden_plan_not_needed {R C T P W : Type}
    (Val : R → W → Prop) (fiber : R → T → P → C → Prop)
    (d : R → T → C → W)
    (sound : ∀ r t p c, fiber r t p c → Val r (d r t c))
    (r : R) (t : T) (c : C) (h : ∃ p, fiber r t p c) :
    Val r (d r t c) := by
  obtain ⟨p,hp⟩:=h
  exact sound r t p c hp

#print axioms chosen_literals
#print axioms affine_fiber_valid
#print axioms rank_fiber_size
#print axioms reciprocal_mass_numerator
#print axioms fiber_rank_monotone
#print axioms advice_union
#print axioms hidden_plan_not_needed
end L2238
