import Std
namespace L2246

-- Clause removal checks inconsistency of all falsifying literals in
-- the ACTUAL row-dependent syndrome fiber, not independent truth bits.
theorem universal_clause {W L : Type} (fiber : W → Prop)
    (member : L → Prop) (truth : W → L → Prop)
    (inconsistent : ¬ ∃ w, fiber w ∧ ∀ l, member l → ¬truth w l)
    (w : W) (hw : fiber w) : ∃ l, member l ∧ truth w l := by
  classical
  by_cases h : ∃ l, member l ∧ truth w l
  · exact h
  · exact False.elim (inconsistent ⟨w,hw,fun l hm ht => h ⟨l,hm,ht⟩⟩)

theorem residual_plan {W C L : Type} (fiber : W → Prop)
    (member : C → L → Prop) (truth : W → L → Prop)
    (genuine : C → Prop) (removed : C → Prop) (plan : C → L)
    (safe : ∀ c, genuine c → removed c →
      ¬ ∃ w, fiber w ∧ ∀ l, member c l → ¬ truth w l)
    (validPlan : ∀ c, genuine c → ¬removed c → member c (plan c))
    (w : W) (hw : fiber w)
    (selected : ∀ c, genuine c → ¬removed c → truth w (plan c)) :
    ∀ c, genuine c → ∃ l, member c l ∧ truth w l := by
  intro c hc
  classical
  by_cases hr : removed c
  · exact universal_clause fiber (member c) (fun w l => truth w l) (safe c hc hr) w hw
  · exact ⟨plan c,validPlan c hc hr,selected c hc hr⟩

-- Residual rank counts restrictions of chosen unit equations on the
-- syndrome kernel, NOT original rank or its remaining dimension.
theorem conditioned_cardinality (d s k : Nat) (h : d=s+k) : 2^d=2^s*2^k := by
  rw [h,Nat.pow_add]

theorem rank_difference (r s joint : Nat) (h : joint=r+s) : joint-r=s := by omega

-- Repair output is an actual row witness test; it does not require
-- recovering the existential private clause-selection plan.
theorem hidden_plan_repair {R C P S W : Type} (Val : R → W → Prop)
    (accepted : R → C → P → S → Prop) (dec : R → C → S → W)
    (sound : ∀ r c p s, accepted r c p s → Val r (dec r c s))
    (r : R) (c : C) (s : S)
    (h : ∃ p, accepted r c p s) : Val r (dec r c s) := by
  obtain ⟨p,hp⟩:=h
  exact sound r c p s hp

theorem selected_repair_advice {R C S W : Type} (Val : R → W → Prop)
    (dec : R → C → S → W) (cs : List C) (ss : List S) (r : R)
    (covered : (∃ w, Val r w) →
      ∃ c ∈ cs, ∃ s ∈ ss, Val r (dec r c s)) :
    (∃ c ∈ cs, ∃ s ∈ ss, Val r (dec r c s)) ↔ ∃ w, Val r w := by
  constructor
  · rintro ⟨c,_,s,_,h⟩; exact ⟨dec r c s,h⟩
  · exact covered

-- A parity clause can hold throughout a nontrivial syndrome fiber
-- although neither individual literal is fixed true.
theorem xor_clause_true (x y : Bool) (h : (x ^^ y)=false) : (x || !y) = true := by
  cases x <;> cases y <;> simp_all

theorem xor_clause_other (x y : Bool) (h : (x ^^ y)=false) : (!x || y) = true := by
  cases x <;> cases y <;> simp_all

#print axioms universal_clause
#print axioms residual_plan
#print axioms conditioned_cardinality
#print axioms rank_difference
#print axioms hidden_plan_repair
#print axioms selected_repair_advice
#print axioms xor_clause_true
#print axioms xor_clause_other
end L2246
