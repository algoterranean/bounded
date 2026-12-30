import Std
namespace Hull2535

/-- External kernel: fixed proof-size caps exhaust all represented proofs.
A cofinal family of tautologies avoiding every cap forces the lower-bound
sentence, even if the desired bound is larger than all represented caps. -/
theorem cofinal_hard_family
    {F P C : Type} (ge : F → F → Prop)
    (within : P → C → Prop) (cap : Nat → C) (target : F → C)
    (taut : F → Prop) (proof : F → P → Prop)
    (g : Nat → F)
    (cofinal : ∀ x, ∃ j, ge (g j) x)
    (trueFam : ∀ j, taut (g j))
    (exhaust : ∀ p, ∃ k, within p (cap k))
    (hard : ∀ j k p, within p (cap k) → ¬ proof (g j) p) :
    ∀ x, ∃ f, ge f x ∧ taut f ∧ ∀ p, within p (target f) → ¬ proof f p := by
  intro x
  obtain ⟨j, hj⟩ := cofinal x
  refine ⟨g j, hj, trueFam j, ?_⟩
  intro p _
  obtain ⟨k, hk⟩ := exhaust p
  exact hard j k p hk

/-- Conversely completeness in a seed-bounded model defeats the superpoly
lower-bound sentence when its length cut dominates each external cap. -/
theorem complete_family_nonLB
    {F P C : Type} (ge : F → F → Prop)
    (within : P → C → Prop) (cap : Nat → C) (target : F → C)
    (taut : F → Prop) (proof : F → P → Prop)
    (anchor : F)
    (complete : ∀ f, taut f → ∃ p, proof f p)
    (exhaust : ∀ p, ∃ k, within p (cap k))
    (dom : ∀ f, ge f anchor → ∀ k p, within p (cap k) → within p (target f)) :
    ¬ ∀ x, ∃ f, ge f x ∧ taut f ∧ ∀ p, within p (target f) → ¬ proof f p := by
  intro h
  obtain ⟨f, hf, ht, hhard⟩ := h anchor
  obtain ⟨p, hp⟩ := complete f ht
  obtain ⟨k, hk⟩ := exhaust p
  exact hhard p (dom f hf k p hk) hp

/-- A signed singleton cover yields completeness for the actual receipt-extended
proof predicate, not automatically for the original one. -/
theorem signed_complete {F W C P : Type}
    (bad : F → W → Prop) (receipt : F → C → Prop)
    (prf : F → P → Prop) (embed : C → P)
    (cover : ∀ f, (∃ w, bad f w) ∨ (∃ c, receipt f c))
    (trans : ∀ f c, receipt f c → prf f (embed c)) :
    ∀ f, (∀ w, ¬ bad f w) → ∃ p, prf f p := by
  intro f ht
  cases cover f with
  | inl h =>
    obtain ⟨w, hw⟩ := h
    exact False.elim (ht w hw)
  | inr h =>
    obtain ⟨c, hc⟩ := h
    exact ⟨embed c, trans f c hc⟩

theorem hard_family_blocks_complete {F P C : Type}
    (within : P → C → Prop) (cap : Nat → C)
    (taut : F → Prop) (prf : F → P → Prop) (f : F)
    (ht : taut f) (exhaust : ∀ p, ∃ k, within p (cap k))
    (hard : ∀ k p, within p (cap k) → ¬ prf f p) :
    ¬ ∀ g, taut g → ∃ p, prf g p := by
  intro h
  obtain ⟨p, hp⟩ := h f ht
  obtain ⟨k, hk⟩ := exhaust p
  exact hard k p hk hp

/-- If the target lower-bound sentence fails at an anchor despite true
hard-family facts, its promised proof necessarily escapes every cap. -/
theorem countermodel_forces_escape {F P C : Type}
    (ge : F → F → Prop) (within : P → C → Prop)
    (cap : Nat → C) (target : F → C) (taut : F → Prop) (prf : F → P → Prop)
    (anchor f : F) (hf : ge f anchor) (ht : taut f)
    (counter : ∀ g, ge g anchor → taut g → ∃ p, within p (target g) ∧ prf g p)
    (hard : ∀ k p, within p (cap k) → ¬ prf f p) :
    ∃ p, within p (target f) ∧ prf f p ∧ ∀ k, ¬ within p (cap k) := by
  obtain ⟨p, hp, hpr⟩ := counter f hf ht
  exact ⟨p, hp, hpr, fun k hk => hard k p hk hpr⟩

/-- Finite union property at one common favorable ultrafilter. -/
theorem finite_menu_select {Seed : Type} (large : (Seed → Prop) → Prop)
    (emptySmall : ¬ large (fun _ => False))
    (union : ∀ P Q, large (fun x => P x ∨ Q x) → large P ∨ large Q)
    (S : List (Seed → Prop))
    (h : large (fun x => ∃ P ∈ S, P x)) : ∃ P ∈ S, large P := by
  induction S with
  | nil =>
    apply False.elim
    apply emptySmall
    simpa using h
  | cons P Ps ih =>
    have hh : large (fun x => P x ∨ ∃ Q ∈ Ps, Q x) := by
      simpa only [List.mem_cons, exists_eq_or_imp] using h
    cases union P (fun x => ∃ Q ∈ Ps, Q x) hh with
    | inl hp => exact ⟨P, by simp, hp⟩
    | inr ht =>
      obtain ⟨Q,hq,hQ⟩ := ih ht
      exact ⟨Q, by simp [hq], hQ⟩

-- Infinite choices cannot be exchanged for the finite menu property:
-- seed encodes a column and an unbounded repetition index.
def S0 (j : Nat) (m : Nat × Nat) : Prop := m.1 = j
def Bi (i : Nat) (m : Nat × Nat) : Prop := i ≤ m.1

theorem every_finite_prefix (n : Nat) :
    ∃ j, ∀ t, S0 j (j,t) ∧ ∀ i, i ≤ n → Bi i (j,t) := by
  exact ⟨n, fun t => ⟨rfl,fun i h=>h⟩⟩

theorem no_fixed_producer (j : Nat) : ¬ ∃ m, S0 j m ∧ Bi (j+1) m := by
  intro h
  obtain ⟨m,hm,hb⟩ := h
  unfold S0 at hm
  unfold Bi at hb
  rw [hm] at hb
  omega

#print axioms cofinal_hard_family
#print axioms complete_family_nonLB
#print axioms signed_complete
#print axioms hard_family_blocks_complete
#print axioms countermodel_forces_escape
#print axioms finite_menu_select
#print axioms every_finite_prefix
#print axioms no_fixed_producer
end Hull2535
