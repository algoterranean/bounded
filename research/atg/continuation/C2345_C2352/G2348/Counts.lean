import Std
namespace ATG.G2348

theorem heavy_subset {N : Type} (Heavy Hit : N → Prop)
    (sound : ∀ n, Heavy n → Hit n) :
    ∀ n, Heavy n → Hit n := sound

theorem partial_converges {N : Type} (Heavy Hit : N → Prop)
    (conv : Prop) (sound : ∀ n, Heavy n → Hit n)
    (h : (∃ n, Hit n) → conv) :
    (∃ n, Heavy n) → conv := by
  intro p
  obtain ⟨n,hn⟩ := p
  exact h ⟨n,sound n hn⟩

theorem filtered_scan {W : Type} (Val : W → Prop) (s : List W)
    (hit : ∃ w, w ∈ s ∧ Val w) : ∃ w, Val w := by
  obtain ⟨w,_,h⟩ := hit
  exact ⟨w,h⟩

theorem seed_independent (valid : Bool) (c : Nat) :
    (if valid then (c+2 : Nat) else 0) ≥ 1 ↔ valid = true := by
  cases valid <;> simp <;> omega

theorem effective_superset (hCount a b : Nat)
    (sub : a≤hCount) (bound : hCount≤b) : a≤b := Nat.le_trans sub bound

theorem finite_suite_bound (a b c d : Nat) (h1 : a≤c) (h2 : b≤d) :
    a+b≤c+d := Nat.add_le_add h1 h2

#print axioms heavy_subset
#print axioms partial_converges
#print axioms filtered_scan
#print axioms seed_independent
#print axioms effective_superset
#print axioms finite_suite_bound
end ATG.G2348
