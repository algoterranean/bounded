import Std
namespace L2214

-- A maximal matching's row/column endpoints cover every bad crossed pair.
def matching {R C : Type} (bad : R → C → Prop) (es : List (R × C)) : Prop :=
  (∀ e ∈ es, bad e.1 e.2) ∧
  (es.map Prod.fst).Nodup ∧ (es.map Prod.snd).Nodup

theorem endpoint_cover {R C : Type} (bad : R → C → Prop) (es : List (R × C))
    (hm : matching bad es)
    (maximal : ∀ r c, bad r c → ¬ matching bad ((r,c)::es))
    (r : R) (c : C) (hb : bad r c) :
    r ∈ es.map Prod.fst ∨ c ∈ es.map Prod.snd := by
  classical
  by_cases hr : r ∈ es.map Prod.fst
  · exact Or.inl hr
  · by_cases hc : c ∈ es.map Prod.snd
    · exact Or.inr hc
    · have hnew : matching bad ((r,c)::es) := by
        refine ⟨?_,?_,?_⟩
        · intro e he
          rcases List.mem_cons.mp he with h|h
          · subst e; exact hb
          · exact hm.1 e h
        · simp [hr,hm.2.1]
        · simp [hc,hm.2.2]
      exact False.elim (maximal r c hb hnew)

theorem endpoints_paid {R C : Type} (es : List (R × C)) :
    (es.map Prod.fst).length + (es.map Prod.snd).length = 2*es.length := by
  simp [Nat.mul_comm]
  omega

theorem clean_rectangle {R C : Type} (bad : R → C → Prop)
    (rs : List R) (cs : List C)
    (cover : ∀ r c, bad r c → r ∈ rs ∨ c ∈ cs)
    (r : R) (c : C) (hr : r ∉ rs) (hc : c ∉ cs) :
    ¬ bad r c := by
  intro hb
  exact (cover r c hb).elim hr hc

-- Actual Boolean span of remaining witness columns. Only a one-direction
-- completeness fact is needed; rows need not have all satisfying witnesses.
def xorSum {C : Type} (v : C → Bool) : List C → Bool :=
  List.foldr (fun a b => v a ^^ b) false

theorem xor_zero {C : Type} (v : C → Bool) (ls : List C)
    (h : ∀ a ∈ ls, v a = false) : xorSum v ls = false := by
  induction ls with
  | nil => rfl
  | cons z zs ih =>
    have hz := h z (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    simp [xorSum,hz] at ht ⊢
    exact ht

theorem xor_basis_hit {C : Type} (v : C → Bool) (basis : List C) (c : C)
    (span : ∃ ls : List C, (∀ a ∈ ls, a ∈ basis) ∧ v c = xorSum v ls)
    (hit : v c = true) : ∃ a ∈ basis, v a = true := by
  classical
  by_cases h : ∃ a ∈ basis, v a = true
  · exact h
  · have bz : ∀ a ∈ basis, v a = false := by
      intro a ha
      cases he : v a
      · rfl
      · exact False.elim (h ⟨a,ha,he⟩)
    obtain ⟨ls,hl,he⟩ := span
    rw [he,xor_zero v ls (fun a ha => bz a (hl a ha))] at hit
    contradiction

-- Keep each deleted actual witness word as advice. Only deleted rows and
-- old uncovered positive rows need their own hardwired positive keys.
theorem repaired_cover {R C : Type} (sat : R → Prop) (v : R → C → Bool)
    (exceptions : List R) (removed basis selected : List C)
    (sound : ∀ r c, v r c = true → sat r)
    (trueEx : ∀ r ∈ exceptions, sat r)
    (oldCover : ∀ r, sat r → r ∈ exceptions ∨ ∃ c ∈ selected, v r c = true)
    (span : ∀ r, r ∉ exceptions → ∀ c ∈ selected, c ∉ removed →
      ∃ ls : List C, (∀ a ∈ ls, a ∈ basis) ∧ v r c = xorSum (v r) ls)
    (r : R) :
    sat r ↔ r ∈ exceptions ∨ ∃ c ∈ removed ++ basis, v r c = true := by
  classical
  constructor
  · intro h
    by_cases he : r ∈ exceptions
    · exact Or.inl he
    · rcases oldCover r h with hex | ⟨c,hc,hit⟩
      · exact False.elim (he hex)
      · by_cases hm : c ∈ removed
        · exact Or.inr ⟨c, List.mem_append.mpr (Or.inl hm), hit⟩
        · obtain ⟨a,ha,ht⟩ := xor_basis_hit (v r) basis c (span r he c hc hm) hit
          exact Or.inr ⟨a,List.mem_append.mpr (Or.inr ha),ht⟩
  · rintro (he | ⟨c,_,hit⟩)
    · exact trueEx r he
    · exact sound r c hit

-- Agreement on genuine self-owner pairs does not imply crossed
-- agreement. This is independent of source proof syntax.
theorem owner_local_nonunique {R C : Type} (owner : C → R)
    (v : R → C → Bool) (valid : ∀ c, v (owner c) c = true)
    (crossBad : ∃ r c, v r c = false) :
    ∃ f g : R → C → Bool,
      (∀ c, f (owner c) c = g (owner c) c) ∧ f ≠ g := by
  refine ⟨v,fun _ _ => true,valid,?_⟩
  intro h
  obtain ⟨r,c,hc⟩ := crossBad
  have he := congrFun (congrFun h r) c
  change v r c = true at he
  rw [hc] at he
  contradiction

#print axioms endpoint_cover
#print axioms endpoints_paid
#print axioms clean_rectangle
#print axioms xor_zero
#print axioms xor_basis_hit
#print axioms repaired_cover
#print axioms owner_local_nonunique
end L2214
