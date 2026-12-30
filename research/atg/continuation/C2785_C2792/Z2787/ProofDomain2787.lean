import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Z2787
open Set Filter

-- Certificates classified by the standard unary FP generator that produced
-- them. Finite portfolios can be combined by running their verifiers.
variable {P Q : Type} (A : P → Nat → Prop) (B : Q → Nat → Prop)

def Domain {R : Type} (C : R → Nat → Prop) (U : Ultrafilter Nat) : Prop :=
  ∃ r, {m | C r m} ∈ U

def UniformTail : Prop := ∀ p, ∃ q, ∃ k, ∀ m ≥ k, A p m → B q m

def EveryNonprincipal : Prop :=
  ∀ U : Ultrafilter Nat, (U : Filter Nat) ≤ atTop → Domain A U → Domain B U

def Portfolio : Prop :=
  ∀ l : List Q, ∃ q, ∀ m, (∃ r ∈ l, B r m) → B q m

theorem tails_to_domains (h : UniformTail A B) : EveryNonprincipal A B := by
  intro U hU hp
  obtain ⟨p,hp⟩ := hp
  obtain ⟨q,k,hq⟩ := h p
  have hk : {m : Nat | k ≤ m} ∈ U :=
    hU (mem_atTop_sets.mpr ⟨k, fun _ hm => hm⟩)
  exact ⟨q, mem_of_superset (inter_mem hp hk) (fun m hm => hq m hm.2 hm.1)⟩

-- Finite support for a family of constraints: P proof accepted,
-- no selected Q proof accepted, and arbitrary finite lower cutoffs.
def constraintFamily (p:P) : Set (Set Nat) :=
  {{m | A p m}} ∪ Set.range (fun q : Q => {m | ¬ B q m}) ∪
  Set.range (fun k : Nat => {m | k ≤ m})

theorem finite_constraints (p:P) (T : Finset (Set Nat))
    (hT : (T : Set (Set Nat)) ⊆ constraintFamily A B p) :
    ∃ l : List Q, ∃ k : Nat, ∀ m ≥ k, A p m →
      (∀ q ∈ l, ¬ B q m) → ∀ s ∈ T, m ∈ s := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨[],0,by simp⟩
  | @insert s T hs ih =>
    have hsub : (T : Set (Set Nat)) ⊆ constraintFamily A B p :=
      fun t ht => hT (Finset.mem_insert_of_mem ht)
    obtain ⟨l,k,h⟩ := ih hsub
    have hf : s ∈ constraintFamily A B p := hT (Finset.mem_insert_self _ _)
    rcases hf with (hf|hf)|hf
    · have he : s = {m | A p m} := hf
      subst s
      refine ⟨l,k,?_⟩
      intro m hm ha hb t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ha
      · exact h m hm ha hb t ht
    · obtain ⟨q,rfl⟩ := hf
      refine ⟨q::l,k,?_⟩
      intro m hm ha hb t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hb q (by simp)
      · exact h m hm ha (fun r hr => hb r (by simp [hr])) t ht
    · obtain ⟨j,rfl⟩ := hf
      refine ⟨l,max k j,?_⟩
      intro m hm ha hb t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact le_trans (le_max_right _ _) hm
      · exact h m (le_trans (le_max_left _ _) hm) ha hb t ht

theorem nonprincipal_countermodel (combine : Portfolio B) (p:P)
    (fail : ∀ q k, ∃ m ≥ k, A p m ∧ ¬ B q m) :
    ∃ U : Ultrafilter Nat, (U : Filter Nat) ≤ atTop ∧ Domain A U ∧ ¬ Domain B U := by
  classical
  have hFIP : ∀ T : Finset (Set Nat), (T : Set (Set Nat)) ⊆ constraintFamily A B p →
      (⋂₀ (T : Set (Set Nat))).Nonempty := by
    intro T hT
    obtain ⟨l,k,h⟩ := finite_constraints A B p T hT
    obtain ⟨q,hq⟩ := combine l
    obtain ⟨m,hm,ha,hb⟩ := fail q k
    have hnone : ∀ r ∈ l, ¬ B r m := fun r hr hv => hb (hq m ⟨r,hr,hv⟩)
    exact ⟨m, Set.mem_sInter.mpr (h m hm ha hnone)⟩
  obtain ⟨U,hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty _ hFIP
  refine ⟨U,?_,?_,?_⟩
  · intro s hs
    obtain ⟨k,hk⟩ := mem_atTop_sets.mp hs
    apply mem_of_superset (hU (Or.inr ⟨k,rfl⟩))
    exact hk
  · exact ⟨p,hU (Or.inl (Or.inl rfl))⟩
  · rintro ⟨q,hq⟩
    have hn : ({m | B q m} : Set Nat)ᶜ ∈ U := hU (Or.inl (Or.inr ⟨q,rfl⟩))
    exact (Ultrafilter.compl_mem_iff_notMem.mp hn) hq

theorem all_hulls_iff (combine : Portfolio B) :
    EveryNonprincipal A B ↔ UniformTail A B := by
  constructor
  · intro h p
    by_contra hn
    push_neg at hn
    obtain ⟨U,hU,ha,hb⟩ := nonprincipal_countermodel A B combine p hn
    exact hb (h U hU ha)
  · exact tails_to_domains A B

-- When the P generator always supplies a valid proof, and the Q side
-- has a superpolynomial proof-size lower bound, strictness is automatic
-- in every nonprincipal hull, not merely a selected diagonal hull.
theorem universal_separation (p:P) (hp:∀ m,A p m)
    (noQ:∀ q,∃ k,∀ m ≥ k,¬ B q m) (U:Ultrafilter Nat)
    (hU:(U:Filter Nat)≤atTop) : Domain A U ∧ ¬Domain B U := by
  refine ⟨⟨p,?_⟩,?_⟩
  · exact mem_of_superset univ_mem (fun m _=>hp m)
  · rintro ⟨q,hq⟩
    obtain ⟨k,hk⟩:=noQ q
    have hn : ({m|B q m}:Set Nat)ᶜ ∈ U :=
      hU (mem_atTop_sets.mpr ⟨k,hk⟩)
    exact (Ultrafilter.compl_mem_iff_notMem.mp hn) hq

#print axioms tails_to_domains
#print axioms finite_constraints
#print axioms nonprincipal_countermodel
#print axioms all_hulls_iff
#print axioms universal_separation
end Z2787
