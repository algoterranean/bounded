import Mathlib.Data.Finset.Card
namespace ATG.C3075

theorem private_budget (p : Nat) : p < 2^p := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [Nat.pow_succ]
    omega

theorem enough_parity (k s p : Nat) (h : s+p < k) :
    p < 2^(k-s-1) := by
  have hp : p ≤ k-s-1 := by omega
  exact Nat.lt_of_lt_of_le (private_budget p) (Nat.pow_le_pow_right (by decide) hp)

-- Abstract exact deletion count: the candidate menu has more indices
-- than the touched list, hence one is untouched. No injectivity issue.
theorem untouched_menu {α : Type} [DecidableEq α] (L B : List α)
    (hd : L.Nodup) (h : B.length < L.length) :
    ∃ x, x ∈ L ∧ x ∉ B := by
  classical
  by_cases H : ∃ x, x ∈ L ∧ x ∉ B
  · exact H
  · exfalso
    have hs : L ⊆ B := by
      intro x hx
      by_cases hb : x ∈ B
      · exact hb
      · exact False.elim (H ⟨x,hx,hb⟩)
    have hf : L.toFinset ⊆ B.toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (hs (List.mem_toFinset.mp hx))
    have hc := Finset.card_le_card hf
    rw [List.toFinset_card_of_nodup hd] at hc
    exact (Nat.not_lt_of_ge (hc.trans (List.toFinset_card_le B))) h

-- A certificate restriction kernel needs only one untouched hard block.
theorem no_shallow_leaf {α β : Type} (L B : List α)
    (hd : L.Nodup) (h : B.length < L.length) [DecidableEq α]
    (Cert : β → Prop) (hard : α → Prop)
    (bad : ∀ x, x ∈ L → hard x)
    (restrict : ∀ x, x ∈ L → x ∉ B → ∀ c, Cert c → ¬hard x) :
    ∀ c, ¬Cert c := by
  obtain ⟨x,hx,hb⟩ := untouched_menu L B hd h
  intro c hc
  exact restrict x hx hb c hc (bad x hx)

#print axioms private_budget
#print axioms enough_parity
#print axioms untouched_menu
#print axioms no_shallow_leaf
end ATG.C3075
