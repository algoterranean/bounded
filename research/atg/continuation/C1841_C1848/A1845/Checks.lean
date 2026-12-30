import Std
namespace A1845

theorem low_cut_hit {I : Type} (C : (I → Prop) → Prop)
    (mono : ∀ A B, (∀ i, A i → B i) → C A → C B)
    (D A : I → Prop) (r : I → Nat) (top : Nat)
    (cut : ¬ C (fun i => ¬ (D i ∧ r i < top))) (good : C A) :
    ∃ i, A i ∧ D i ∧ r i < top := by
  classical
  by_cases h : ∃ i, A i ∧ D i ∧ r i < top
  · exact h
  · exfalso
    apply cut
    apply mono A _ _ good
    intro i hi hlow
    exact h ⟨i, hi, hlow.1, hlow.2⟩

theorem no_cut_abstract_mask {I : Type} (C : (I → Prop) → Prop)
    (L : I → Prop) (good : C (fun i => ¬ L i)) :
    ∃ A : I → Prop, C A ∧ ∀ i, A i → ¬ L i :=
  ⟨fun i => ¬ L i, good, fun _ h => h⟩

theorem rank_chain_nodup {I : Type} (r : I → Nat) (l : List I)
    (h : l.Pairwise (fun a b => r b < r a)) : l.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.imp _ h
  intro a b hab heq
  subst b
  exact Nat.lt_irrefl _ hab

theorem compressed_chain_bound (l : List Nat) (n : Nat)
    (h : l.Pairwise (fun a b => b < a)) (bound : ∀ a ∈ l, a < n) :
    l.length ≤ n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    have hn := bound a (by simp)
    have hs := List.pairwise_cons.mp h
    have hl := ih a hs.2 hs.1
    simp only [List.length_cons]
    omega

#print axioms low_cut_hit
#print axioms no_cut_abstract_mask
#print axioms rank_chain_nodup
#print axioms compressed_chain_bound
end A1845
