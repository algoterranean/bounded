import Std
namespace R1953

theorem projectedMin {W Y : Type} (val : W → Prop) (A : Y → Prop)
    (proj : W → Y) (lessW : W → W → Prop) (lessY : Y → Y → Prop)
    (project : ∀ w, val w → A (proj w))
    (lift : ∀ y, A y → ∃ w, val w ∧ proj w = y)
    (prior : ∀ u v, lessY (proj u) (proj v) → lessW u v)
    (w : W) (hw : val w) (hm : ∀ u, val u → ¬lessW u w) :
    A (proj w) ∧ ∀ y, A y → ¬lessY y (proj w) := by
  refine ⟨project w hw,?_⟩
  intro y hy hlt
  obtain ⟨u,hu,hp⟩ := lift y hy
  exact hm u hu (prior u w (by simpa [hp] using hlt))

theorem leastGivesMin {W C : Type} (val : W → Prop) (less : W → W → Prop)
    (lessVal : W → W → Prop) (neg : W → C → Prop)
    (project : ∀ w z, lessVal w z → val z ∧ less z w)
    (complete : ∀ w, (∀ z, ¬lessVal w z) → ∃ c, neg w c)
    (w : W) (hw : val w) (hm : ∀ z, val z → ¬less z w) :
    ∃ c, val w ∧ neg w c := by
  obtain ⟨c,hc⟩ := complete w (fun z hz => hm z (project w z hz).1 (project w z hz).2)
  exact ⟨c,hw,hc⟩

theorem freshFromCount (candidates excluded : Nat) (h : excluded < candidates) :
    ¬candidates ≤ excluded := Nat.not_le_of_lt h

theorem recordBoundFails {F C : Type} (neg : F → C → Prop) (len : C → Nat)
    (A : Nat) (f : F) (beyond : ∀ c, neg f c → A < len c) :
    ¬∃ c, neg f c ∧ len c ≤ A := by
  intro h
  obtain ⟨c,hc,hl⟩ := h
  exact Nat.not_le_of_lt (beyond c hc) hl

theorem prefixFeasible (p : List Bool) : ∃ w : List Bool, w.take p.length = p ∧ w.getLast? = some true := by
  refine ⟨p ++ [true], ?_, ?_⟩ <;> simp

#print axioms projectedMin
#print axioms leastGivesMin
#print axioms freshFromCount
#print axioms recordBoundFails
#print axioms prefixFeasible
end R1953
