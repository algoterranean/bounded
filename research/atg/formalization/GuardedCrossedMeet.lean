import GuardedDualJointTheorem
import TV0MixedSemanticOrder

namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms
noncomputable section

/-- The jointly omitted disjunction is a literal old-language sentence
    unprovable over the COMPLETE mixed source, without a hardness or
    finite-avoidance assumption. -/
theorem twoPrime_joint_nonproof (p q : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq : p≠q) {s t b : ℝ} (hs : 0≤s) (ht : 0≤t) (hbs : b≤s) (hbt : b≤t)
    (a d c e : Nat) (ha : 0<a) (hd : 0<d) (had : a<d)
    (hc : 0<c) (he : 0<e) (hce : c<e)
    (hsa : s<rate a d) (htc : t<rate c e) :
    ¬Provable (closedTwoPrime p q s t b)
      (.or (universalClose (guardedNativeGrant a d p))
        (universalClose (guardedNativeGrant c e q))) := by
  obtain ⟨M,hM,⟨w⟩,hp,hq⟩:=twoPrime_joint_model p q hpq hs ht hbs hbt a d c e ha hd had hc he hce hsa htc
  apply countermodel_nonproof M hM (fun _=>M.zero) (fun _=>w)
  rintro (h|h)
  · exact hp _ _ h
  · exact hq _ _ h

/-- For any strictly crossed mixed-prime stages, the actual deductive
    intersection strictly contains the coordinatewise minimum theory.
    The separating sentence is a finite disjunction of two larger grants,
    not an artifact of an abstract resource-coordinate lattice. -/
theorem crossed_closed_meet_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0≤s) (ht : 0≤t) (hS : s<S) (hT : t<T)
    (hS1 : S≤1) (hT1 : T≤1) (hbs : b≤s) (hbt : b≤t) :
    ∃ z : FullFormula, fullScoped 0 0 z ∧
      Provable (closedTwoPrime p q S t b) z ∧
      Provable (closedTwoPrime p q s T b) z ∧
      ¬Provable (closedTwoPrime p q s t b) z := by
  obtain ⟨a,d,ha,hd,had,hsa,haS⟩:=exists_rate_between hs hS hS1
  obtain ⟨c,e,hc,he,hce,htc,hcT⟩:=exists_rate_between ht hT hT1
  let X:=universalClose (guardedNativeGrant a d p)
  let Y:=universalClose (guardedNativeGrant c e q)
  have hp : closedTwoPrime p q S t b X :=
    ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,hd,had,haS,by simp⟩),rfl⟩
  have hq : closedTwoPrime p q s T b Y :=
    ⟨_,Or.inr (Or.inr (Or.inl ⟨c,e,0,hc,he,hce,hcT,by simp⟩)),rfl⟩
  exact ⟨.or X Y,⟨universalClose_closed _,universalClose_closed _⟩,
    .orIL (.axiomOf hp),.orIR (.axiomOf hq),
    twoPrime_joint_nonproof p q hpq hs ht hbs hbt a d c e ha hd had hc he hce hsa htc⟩

/-- The same crossed separation holds for semantic consequences, using
    one concrete nonempty-sorted model of the minimum. -/
theorem crossed_semantic_meet_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t S T b : ℝ} (hs : 0≤s) (ht : 0≤t) (hS : s<S) (hT : t<T)
    (hS1 : S≤1) (hT1 : T≤1) (hbs : b≤s) (hbt : b≤t) :
    ∃ z : FullFormula,
      semanticClosed (closedTwoPrime p q S t b) z ∧
      semanticClosed (closedTwoPrime p q s T b) z ∧
      ¬semanticClosed (closedTwoPrime p q s t b) z := by
  obtain ⟨a,d,ha,hd,had,hsa,haS⟩:=exists_rate_between hs hS hS1
  obtain ⟨c,e,hc,he,hce,htc,hcT⟩:=exists_rate_between ht hT hT1
  let X:=universalClose (guardedNativeGrant a d p)
  let Y:=universalClose (guardedNativeGrant c e q)
  have hp : closedTwoPrime p q S t b X :=
    ⟨_,Or.inr (Or.inl ⟨a,d,0,ha,hd,had,haS,by simp⟩),rfl⟩
  have hq : closedTwoPrime p q s T b Y :=
    ⟨_,Or.inr (Or.inr (Or.inl ⟨c,e,0,hc,he,hce,hcT,by simp⟩)),rfl⟩
  have hscope : fullScoped 0 0 (.or X Y) := ⟨universalClose_closed _,universalClose_closed _⟩
  refine ⟨.or X Y,⟨hscope,fun M hM n ss=>Or.inl (hM _ hp n ss)⟩,
    ⟨hscope,fun M hM n ss=>Or.inr (hM _ hq n ss)⟩,?_⟩
  intro H
  obtain ⟨M,hM,⟨w⟩,hX,hY⟩:=twoPrime_joint_model p q hpq hs ht hbs hbt a d c e ha hd had hc he hce hsa htc
  rcases H.2 M hM (fun _=>M.zero) (fun _=>w) with h|h
  · exact hX _ _ h
  · exact hY _ _ h

#print axioms twoPrime_joint_nonproof
#print axioms crossed_closed_meet_strict
#print axioms crossed_semantic_meet_strict
end
end ATG.GuardedDualPrograms
