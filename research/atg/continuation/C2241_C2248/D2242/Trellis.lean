import Std
namespace D2242

def satClause (c : List (Nat × Bool)) (w : Nat → Bool) : Prop :=
  ∃ x ∈ c, w x.1 = x.2
def satAll (cs : List (List (Nat × Bool))) (w : Nat → Bool) : Prop :=
  ∀ c ∈ cs, satClause c w

-- Actual literal specialization, with no semantic appeal to arbitrary FP:
-- if the assigned bit did not satisfy the clause, delete precisely its
-- literal occurrences. This preserves truth under the same assignment.
theorem specialize_false (c : List (Nat × Bool)) (w : Nat → Bool)
    (t : Nat) (b : Bool) (hw : w t = b)
    (hmiss : (t,b) ∉ c) :
    satClause c w ↔ satClause (c.filter fun x => decide (x.1 ≠ t)) w := by
  constructor
  · rintro ⟨⟨i,a⟩,hm,hv⟩
    have hi : i ≠ t := by
      intro e
      subst i
      have ha : a = b := hv.symm.trans hw
      subst a
      exact hmiss hm
    exact ⟨(i,a),List.mem_filter.mpr ⟨hm,by simpa using hi⟩,hv⟩
  · rintro ⟨x,hm,hv⟩
    exact ⟨x,(List.mem_filter.mp hm).1,hv⟩

theorem specialize_true (c : List (Nat × Bool)) (w : Nat → Bool)
    (t : Nat) (b : Bool) (hw : w t = b) (h : (t,b) ∈ c) :
    satClause c w := ⟨(t,b),h,hw⟩

-- Duplicate suffix obligations can be merged by literal membership
-- equality, without requiring any common cross-row variable map.
theorem dedup_suffix (cs ds : List (List (Nat × Bool))) (w : Nat → Bool)
    (h : ∀ c, c ∈ cs ↔ c ∈ ds) : satAll cs w ↔ satAll ds w := by
  constructor
  · intro hc c hm
    exact hc c ((h c).mpr hm)
  · intro hd c hm
    exact hd c ((h c).mp hm)

theorem taut_clause (c : List (Nat × Bool)) (w : Nat → Bool) (t : Nat)
    (h0 : (t,false) ∈ c) (h1 : (t,true) ∈ c) : satClause c w := by
  cases h : w t
  · exact ⟨(t,false), h0,h⟩
  · exact ⟨(t,true), h1,h⟩

-- Equal public accumulated syndrome and equal residual constraint set
-- imply exactly equal suffix acceptance. The same suffix can finish
-- either representative prefix.
theorem merge_state {S : Type} (eqn : S → S → Prop)
    (y y' z : S) (cs ds : List (List (Nat × Bool))) (w : Nat → Bool)
    (hs : y=y') (hc : ∀ c, c ∈ cs ↔ c ∈ ds) :
      (eqn y z ∧ satAll cs w) ↔ (eqn y' z ∧ satAll ds w) := by
  rw [hs,dedup_suffix cs ds w hc]

theorem xor_suffix (a b c:Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem syndrome_equiv (a b c:Bool) : (a ^^ b = c) ↔ (b = (a ^^ c)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem state_budget (j k h:Nat) (H:j+k≤h) :
    2^j*2^k≤2^h := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) H

theorem accepting_repair {W C : Type} (Valid : W → Prop)
    (project : W → C) (decode : C → Option W)
    (complete : ∀ u, Valid u → ∃ v, decode (project u)=some v ∧ Valid v)
    (u : W) (h : Valid u) :
    ∃ v, decode (project u)=some v ∧ Valid v := complete u h

#print axioms specialize_false
#print axioms specialize_true
#print axioms dedup_suffix
#print axioms taut_clause
#print axioms merge_state
#print axioms xor_suffix
#print axioms syndrome_equiv
#print axioms state_budget
#print axioms accepting_repair
end D2242
