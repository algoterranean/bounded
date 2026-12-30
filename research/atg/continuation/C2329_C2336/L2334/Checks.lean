import Std
namespace L2334

theorem genuine_cnf_witness_projects {X Y W : Type}
    (f : X → Y) (project : W → X) (valid : Y → W → Prop)
    (h : ∀ y w, valid y w → f (project w) = y)
    (y : Y) (w : W) (hv : valid y w) :
    f (project w) = y :=
  h y w hv

theorem compact_policy_inverts {X Y C W : Type}
    (f : X → Y) (project : W → X) (context : Y → C)
    (recover : C → W) (valid : Y → W → Prop)
    (transport : ∀ y w, valid y w → f (project w) = y)
    (x : X) (hit : valid (f x) (recover (context (f x)))) :
    f (project (recover (context (f x)))) = f x :=
  transport _ _ hit

theorem alphabet_decoder_cover_inverts {X Y C W S : Type}
    (f : X → Y) (project : W → X) (context : Y → C)
    (decode : C → S → W) (valid : Y → W → Prop)
    (transport : ∀ y w, valid y w → f (project w) = y)
    (x : X) (alphabet : List S)
    (hit : ∃ s ∈ alphabet, valid (f x) (decode (context (f x)) s)) :
    ∃ s ∈ alphabet, f (project (decode (context (f x)) s)) = f x := by
  obtain ⟨s, hs, hv⟩ := hit
  exact ⟨s, hs, transport _ _ hv⟩

theorem delay_budget_enumerates (n budget : Nat)
    (h : 2^n ≤ budget) :
    min (2^n) budget = 2^n :=
  Nat.min_eq_left h

theorem every_index_within_fuel (n budget j : Nat)
    (h : 2^n ≤ budget) (hj : j < 2^n) :
    j < min (2^n) budget := by rw [Nat.min_eq_left h]; exact hj

theorem irrelevant_delayed_pair {P A B : Prop} (h : P) :
    A ∨ B ∨ P := Or.inr (Or.inr h)

theorem old_no_valid_challenge_fails {Val Q : Prop}
    (h : Q → ¬ Val) (hv : Val) : ¬ Q :=
  fun hq => h hq hv

#print axioms genuine_cnf_witness_projects
#print axioms compact_policy_inverts
#print axioms alphabet_decoder_cover_inverts
#print axioms delay_budget_enumerates
#print axioms every_index_within_fuel
#print axioms irrelevant_delayed_pair
#print axioms old_no_valid_challenge_fails
end L2334
