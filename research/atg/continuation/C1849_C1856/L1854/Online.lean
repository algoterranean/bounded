import Std

namespace L1854
-- A common solution survives deletion of any genuinely invalid row.
theorem common_survives {Q Row : Type} (scope : Q → Row) (U T : Row → Prop)
    (star : Q) (hu : U (scope star)) (ht : T (scope star))
    (r : Row) (bad : ¬T r) : U (scope star) ∧ scope star ≠ r := by
  exact ⟨hu, fun e => bad (e ▸ ht)⟩

-- Exact factor projection and genuine lifts require no shared latent equality.
theorem project_glue {I Q W : Type} (C : I → Q → W → Prop)
    (T : I → Q → Prop) (sel : I → Q → W)
    (sound : ∀ i q w, C i q w → T i q)
    (complete : ∀ i q, T i q → C i q (sel i q)) (q : Q) :
    (∃ ws : I → W, ∀ i, C i q (ws i)) ↔ ∀ i, T i q := by
  constructor
  · rintro ⟨ws, h⟩ i
    exact sound i q (ws i) (h i)
  · intro h
    exact ⟨fun i => sel i q, fun i => complete i q (h i)⟩

-- Distinct paid deletion decreases positive remaining row fuel.
theorem deletion_fuel (P d : Nat) (h : d < P) : P - (d+1) < P - d := by omega

-- Fallback contributes at most one profile per failed attempt, and the
-- candidate is fixed until one row is deleted.
theorem path_budget (P f c b : Nat) (hf : f ≤ P) (hc : c ≤ f+1) (hb : b ≤ f) : c+b ≤ 2*P+1 := by omega

-- Retained row update is a deterministic reconstruction from prestate and index.
theorem same_action {S I : Type} (u : S) (upd : S → I → S) (i j : I) (h : i=j) :
    upd u i = upd u j := congrArg (upd u) h

#print axioms common_survives
#print axioms project_glue
#print axioms deletion_fuel
#print axioms path_budget
#print axioms same_action
end L1854
