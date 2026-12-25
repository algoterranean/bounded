import PaperIIIInterpreterAnchoredStage

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.GuardedResourcePrograms ATG.GuardedRationalScales
open ATGPaperIIIInterpreterGrant ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIIModTheory ATGPaperIIINativeOnly
open PaperI.NativeFormula

/-- Optional prime anchor and standard-true pure bounded facts, before any
    nontrivial interpreter resource grant. -/
def anchoredBase (p : Nat) (f : FullFormula) : Prop :=
  V0.Axiom f ∨
  (∃ φ : Formula,f=.bounded φ ∧ ∀ n : NEnv listModel,∀ s : SEnv listModel,Eval listModel n s φ) ∨
  (∃ e : Nat,f=nativeOnly (p^(e+1)))

theorem anchored_base_inclusion (p a d : Nat) : ∀ f,Provable (anchoredBase p) f→Provable (anchoredStage p a d) f := by
  intro f hf
  apply derives_mono _ hf
  intro z hz
  rcases hz with hV|hT|hM
  · exact Or.inl hV
  · exact Or.inr (Or.inl hT)
  · exact Or.inr (Or.inr (Or.inl hM))

/-- True universal bounded axioms suffice to weaken a derived B grant to
    a smaller rational guard within any anchored interpreter stage. -/
theorem anchored_B_weaken (p c g : Nat) {a d b e : Nat} (hd : 0<d) (hle:a*e≤b*d)
    (H : Provable (anchoredStage p c g) (BGrant b e)) :
    Provable (anchoredStage p c g) (BGrant a d) := by
  unfold BGrant prefixGrant
  apply guarded_axiom_transport (anchoredStage p c g) (pureGuard cnExp a d) (pureGuard cnExp b e)
  · exact .axiomOf (Or.inr (Or.inl ⟨_,rfl,guard_truth_mono hd hle⟩))
  · exact H

/-- The positive full scale is a strict syntactic endpoint of every
    proper anchored interpreter stage. -/
theorem anchoredStage_strict_full (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {a d : Nat} (ha:0<a) (hd:0<d) (had:a<d) :
    (∀ f,Provable (anchoredStage p a d) f→Provable (anchoredStage p 1 1) f) ∧
      ¬Provable (anchoredStage p a d) (BGrant 1 1) ∧ Provable (anchoredStage p 1 1) (BGrant 1 1) := by
  let b:=a+d
  let e:=2*d
  have he:0<e:=by dsimp [e];omega
  have hab:a*e<b*d:=by
    dsimp [b,e]
    have hh:=Nat.mul_lt_mul_of_pos_right had hd
    nlinarith
  have hbe:b<e:=by dsimp [b,e];omega
  refine ⟨anchoredStage_mono p hd (by omega),?_,.axiomOf (Or.inr (Or.inr (Or.inr rfl)))⟩
  intro H
  exact (anchoredStage_strict p q hpq ha hd he hab hbe).2.1
    (anchored_B_weaken p a d he (by omega : b*1≤1*e) H)

/-- The optional anchored base is strictly below every positive proper
    rational stage, and also strictly below the full endpoint. -/
theorem anchoredBase_strict (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q)
    {b e : Nat} (hb:0<b) (he:0<e) (hbe:b<e) :
    (∀ f,Provable (anchoredBase p) f→Provable (anchoredStage p b e) f) ∧
      ¬Provable (anchoredBase p) (BGrant b e) ∧ Provable (anchoredStage p b e) (BGrant b e) := by
  have hab:b*e<b*(2*e):=by
    have h:=Nat.mul_pos hb he
    nlinarith
  refine ⟨anchored_base_inclusion p b e,?_,.axiomOf (Or.inr (Or.inr (Or.inr rfl)))⟩
  intro H
  exact (anchoredStage_strict p q hpq hb (by omega : 0<2*e) he hab hbe).2.1
    (anchored_base_inclusion p b (2*e) _ H)

theorem anchoredBase_strict_full (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq:p≠q) :
    (∀ f,Provable (anchoredBase p) f→Provable (anchoredStage p 1 1) f) ∧
      ¬Provable (anchoredBase p) (BGrant 1 1) ∧ Provable (anchoredStage p 1 1) (BGrant 1 1) := by
  refine ⟨anchored_base_inclusion p 1 1,?_,.axiomOf (Or.inr (Or.inr (Or.inr rfl)))⟩
  intro H
  exact (anchoredStage_strict_full p q hpq (a:=1) (d:=2) (by decide) (by decide) (by decide)).2.1
    (anchored_base_inclusion p 1 2 _ H)

#print axioms anchored_base_inclusion
#print axioms anchored_B_weaken
#print axioms anchoredStage_strict_full
#print axioms anchoredBase_strict
#print axioms anchoredBase_strict_full
end ATGPaperIIIInterpreterSchedule
