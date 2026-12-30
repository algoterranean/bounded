import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Lattice.Basic

namespace AnchorClosure2663

inductive PosForm (A : Type) where
  | bot : PosForm A
  | top : PosForm A
  | anchor : A → PosForm A
  | conj : PosForm A → PosForm A → PosForm A
  | disj : PosForm A → PosForm A → PosForm A

def holds {A : Type} (S : Finset A) : PosForm A → Prop
  | .bot => False
  | .top => True
  | .anchor i => i ∈ S
  | .conj p q => holds S p ∧ holds S q
  | .disj p q => holds S p ∨ holds S q

theorem holds_monotone {A : Type} {S T : Finset A} (sub : S ⊆ T)
    (p : PosForm A) : holds S p → holds T p := by
  induction p with
  | bot => exact id
  | top => exact id
  | anchor i => exact fun h => sub h
  | conj p q hp hq => exact fun h => ⟨hp h.1,hq h.2⟩
  | disj p q hp hq => exact fun h => h.elim (fun a => Or.inl (hp a)) (fun b => Or.inr (hq b))

/-- A genuine witness of a row outside the known positive closure reveals
at least one previously unknown anchor. -/
theorem new_anchor {A : Type} [DecidableEq A] (K W : Finset A)
    (p : PosForm A) (outside : ¬ holds K p) (valid : holds W p) :
    ∃ i ∈ W, i ∉ K := by
  by_contra hn
  push_neg at hn
  exact outside (holds_monotone (fun _ hi => hn _ hi) p valid)

theorem advance_strict {A : Type} [DecidableEq A] (K W : Finset A)
    (p : PosForm A) (outside : ¬ holds K p) (valid : holds W p) :
    K ⊂ K ∪ W := by
  obtain ⟨i, hi, hk⟩ := new_anchor K W p outside valid
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
  intro eq
  exact hk (eq ▸ Finset.mem_union_right K hi)

theorem advance_card {A : Type} [DecidableEq A] (K W : Finset A)
    (p : PosForm A) (outside : ¬ holds K p) (valid : holds W p) :
    K.card+1 ≤ (K ∪ W).card :=
  Finset.card_lt_card (advance_strict K W p outside valid)

/-- Fixed rank bounds the count of positive residual rounds, not the number of
rows. This is the finite core; no assertion that ESNL holds. -/
theorem chain_card {A : Type} [DecidableEq A] (K : Nat → Finset A)
    (r : Nat) (grow : ∀ i < r, (K i).card+1 ≤ (K (i+1)).card) :
    (K 0).card + r ≤ (K r).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := ih (fun i hi => grow i (Nat.lt_trans hi (Nat.lt_succ_self r)))
    have hj := grow r (Nat.lt_succ_self r)
    omega

theorem finite_rank_rounds {A : Type} [Fintype A] [DecidableEq A]
    (K : Nat → Finset A) (r : Nat)
    (grow : ∀ i < r, (K i).card+1 ≤ (K (i+1)).card) :
    (K 0).card+r ≤ Fintype.card A :=
  le_trans (chain_card K r grow) (Finset.card_le_univ _)

theorem learned_subset {A : Type} [DecidableEq A] {K W H : Finset A}
    (k : K ⊆ H) (w : W ⊆ H) : K ∪ W ⊆ H :=
  Finset.union_subset k w

#print axioms holds_monotone
#print axioms new_anchor
#print axioms advance_strict
#print axioms advance_card
#print axioms chain_card
#print axioms finite_rank_rounds
#print axioms learned_subset

end AnchorClosure2663
