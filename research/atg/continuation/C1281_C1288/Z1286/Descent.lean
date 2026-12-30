import Std
set_option autoImplicit false
namespace Z1286

-- A descending recoverability basis implies every marked B-index solvable.
-- This is the logical existence skeleton, not the table/runtime algorithm.
theorem descent_solvable {Witness : Type}
    (R : Nat → Witness → Prop) (B seed : Nat → Prop)
    (base : ∀ n, seed n → ∃ w, R n w)
    (step : ∀ m, B m → ¬seed m →
      ∃ n, n < m ∧ (B n ∨ seed n) ∧
        ∀ w, R n w → ∃ v, R m v) :
    ∀ m, B m → ∃ w, R m w := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hb
    by_cases hs : seed m
    · exact base m hs
    · obtain ⟨n, hn, hbn, hl⟩ := step m hb hs
      have hw : ∃ w, R n w := by
        cases hbn with
        | inl hb' => exact ih n hn hb'
        | inr hs' => exact base n hs'
      obtain ⟨w, hRw⟩ := hw
      exact hl w hRw

-- Sound finite lift list on a chosen predecessor witness.
theorem candidate_lift {Witness : Type} (R : Nat → Witness → Prop)
    (m n : Nat) (w : Witness)
    (L : Nat → Nat → Witness → List Witness)
    (hw : R n w)
    (hl : ∀ u, R n u → ∃ v ∈ L m n u, R m v) :
    ∃ v ∈ L m n w, R m v :=
  hl w hw

-- Passing lift must target the actual raw key, not a merely disjunctive
-- superformula. This interface explicitly requires that target relation.
theorem target_projection {Key Witness Aux : Type}
    (Val : Key → Witness → Prop) (R : Aux → Prop)
    (target : Key) (project : Aux → Witness)
    (sound : ∀ c, R c → Val target (project c))
    (c : Aux) (hc : R c) :
    ∃ w, Val target w :=
  ⟨project c,sound c hc⟩

-- Polynomially honest lift image of unbounded sampled lengths remains
-- unbounded (abstract honest upper bound; inverses enumerated externally).
theorem honest_image_unbounded (success : Nat → Prop)
    (index bound : Nat → Nat)
    (unbounded : ∀ N, ∃ n, success n ∧ N < n)
    (honest : ∀ n, success n → n ≤ bound (index n))
    (mono : ∀ a b, a ≤ b → bound a ≤ bound b) :
    ∀ M, ∃ n, success n ∧ M < index n := by
  intro M
  obtain ⟨n, hs, hn⟩ := unbounded (bound M)
  refine ⟨n,hs,?_⟩
  by_cases h : index n ≤ M
  · have hm := mono _ _ h
    have hh := honest n hs
    omega
  · omega

#print axioms descent_solvable
#print axioms candidate_lift
#print axioms target_projection
#print axioms honest_image_unbounded
end Z1286
