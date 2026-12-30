import Std
namespace OracleFloor2955

/- Logic of the same-authority certificate floor: only the external
   construction supplies `floor` and `envelope`. This is not a model proof. -/
theorem no_bounded_definition {F C : Type} (small neg : F → Prop)
    (accept : F → C → Prop) (len : C → Nat) (t : F → Nat)
    (floor : ∀ K, ∃ f, small f ∧ neg f ∧ ∀ c, accept f c → K < len c)
    (envelope : ∃ K, ∀ f, small f → t f ≤ K) :
    ¬ (∀ f, neg f ↔ ∃ c, len c ≤ t f ∧ accept f c) := by
  intro defin
  obtain ⟨K, hK⟩ := envelope
  obtain ⟨f, hs, hn, hf⟩ := floor K
  obtain ⟨c, hl, ha⟩ := (defin f).mp hn
  exact Nat.not_lt_of_ge (Nat.le_trans hl (hK f hs)) (hf c ha)

inductive Verdict where | yes | no | unknown deriving DecidableEq

theorem no_oracle_menu {F C : Type} (small neg : F → Prop)
    (run : F → C → Verdict) (len : C → Nat) (menu : F → List C)
    (floor : ∀ K, ∃ f, small f ∧ neg f ∧ ∀ c, run f c = .no → K < len c)
    (envelope : ∃ K, ∀ f, small f → ∀ c ∈ menu f, len c ≤ K)
    (safe : ∀ f c, neg f → run f c ≠ .yes) :
    ∃ f, small f ∧ neg f ∧ ∀ c ∈ menu f, run f c = .unknown := by
  obtain ⟨K, hK⟩ := envelope
  obtain ⟨f, hs, hn, hf⟩ := floor K
  refine ⟨f, hs, hn, ?_⟩
  intro c hc
  cases hv : run f c with
  | yes => exact False.elim (safe f c hn hv)
  | no => exact False.elim (Nat.not_lt_of_ge (hK f hs c hc) (hf c hv))
  | unknown => rfl

#print axioms no_bounded_definition
#print axioms no_oracle_menu
end OracleFloor2955
