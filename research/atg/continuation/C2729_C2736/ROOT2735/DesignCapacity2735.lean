import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace DesignCapacity2735
open Finset

/-- Every (r+1)-subset in one design block is unique to that block. Choosing
one such subset gives a finite injection, even for arbitrary designs. -/
theorem label_capacity {t u r : Nat}
    (B : Fin t → Finset (Fin u))
    (large : ∀ i, r+1 ≤ (B i).card)
    (overlap : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ r) :
    t ≤ ((Finset.univ : Finset (Fin u)).powersetCard (r+1)).card := by
  classical
  have hchoose : ∀ i : Fin t, ∃ s : Finset (Fin u), s ⊆ B i ∧ s.card = r+1 := by
    intro i
    exact Finset.exists_subset_card_eq (large i)
  choose f hs hc using hchoose
  let g : Fin t → ↥((Finset.univ : Finset (Fin u)).powersetCard (r+1)) :=
    fun i => ⟨f i, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc i⟩⟩
  have inj : Function.Injective g := by
    intro i j h
    by_contra hij
    have he : f i = f j := congrArg Subtype.val h
    have hsub : f i ⊆ B i ∩ B j := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hs i hx,hs j (he ▸ hx)⟩
    have hle := Finset.card_le_card hsub
    have ho := overlap i j hij
    rw [hc i] at hle
    omega
  have hcard := Fintype.card_le_of_injective g inj
  simpa using hcard

theorem label_choose_bound {t u r : Nat}
    (B : Fin t → Finset (Fin u))
    (large : ∀ i, r+1 ≤ (B i).card)
    (overlap : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ r) :
    t ≤ u.choose (r+1) := by
  simpa using (label_capacity B large overlap)

theorem choose_power (u k : Nat) : u.choose k ≤ u^k := by
  induction u generalizing k with
  | zero => cases k <;> simp
  | succ u ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      calc
        u.choose k + u.choose (k+1) ≤ u^k + u^(k+1) := Nat.add_le_add (ih k) (ih (k+1))
        _ = u^k*(u+1) := by rw [pow_succ, Nat.mul_add, Nat.mul_one]; omega
        _ ≤ (u+1)^k*(u+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
        _ = (u+1)^(k+1) := (pow_succ _ _).symm

theorem label_power_bound {t u r : Nat}
    (B : Fin t → Finset (Fin u))
    (large : ∀ i, r+1 ≤ (B i).card)
    (overlap : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ r) :
    t ≤ u^(r+1) :=
  (label_choose_bound B large overlap).trans (choose_power _ _)

theorem overlap_bits_lower {t u r L s : Nat}
    (B : Fin t → Finset (Fin u))
    (large : ∀ i, r+1 ≤ (B i).card)
    (overlap : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ r)
    (labelBits : 2^L ≤ t) (universeBits : u ≤ 2^s) :
    L ≤ s*(r+1) := by
  have h : 2^L ≤ 2^(s*(r+1)) := calc
    2^L ≤ t := labelBits
    _ ≤ u^(r+1) := label_power_bound B large overlap
    _ ≤ (2^s)^(r+1) := Nat.pow_le_pow_left universeBits _
    _ = 2^(s*(r+1)) := (pow_mul _ _ _).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h

/-- If agreement is strictly smaller than the full population then an actual
mismatch exists; used separately for standard truth, not for nonprovability. -/
theorem not_all_agree {X : Type} [Fintype X] [DecidableEq X]
    (f g : X → Bool)
    [DecidablePred (fun i : X => f i = g i)]
    (h : (Finset.univ.filter (fun i : X => f i = g i)).card < Fintype.card X) :
    ∃ x : X, f x ≠ g x := by
  classical
  by_contra hh
  push_neg at hh
  have he : (Finset.univ.filter (fun i : X => f i = g i)) = Finset.univ := by
    ext x
    simp [hh x]
  rw [he] at h
  simp at h

#print axioms label_capacity
#print axioms label_choose_bound
#print axioms choose_power
#print axioms label_power_bound
#print axioms overlap_bits_lower
#print axioms not_all_agree
end DesignCapacity2735

namespace DesignCapacity2735
/-- Complementing both truth bits preserves agreement exactly; the external
circuit-size cost is one NOT gate, not part of this finite identity. -/
theorem complement_agreement {X : Type} [Fintype X] [DecidableEq X]
    (f g : X → Bool) :
    (Finset.univ.filter (fun i : X => !(f i) = !(g i))).card =
    (Finset.univ.filter (fun i : X => f i = g i)).card := by
  classical
  congr 1
  ext x
  simp

/-- Abstract exact standard-witness conversion: if one fixed represented
family is hard on a cofinal window, the existential circuit lower-bound
matrix is true on that same window. This is separate from nonprovability. -/
theorem window_truth
    (A : Nat → Prop) (C D : Type)
    (goodC : Nat → C → Prop) (goodD : Nat → D → Prop)
    (Err : Nat → C → D → Prop)
    (src : Nat → C) (N : Nat) (B : Nat → Nat)
    (cover : ∀ n ≥ N, ∃ m, n ≤ m ∧ m ≤ B n ∧ A m)
    (hard : ∀ m, A m → goodC m (src m) ∧ ∀ d, goodD m d → Err m (src m) d) :
    ∀ n ≥ N, ∃ m c, n ≤ m ∧ m ≤ B n ∧ goodC m c ∧ ∀ d, goodD m d → Err m c d := by
  intro n hn
  obtain ⟨m,hl,hu,hm⟩ := cover n hn
  exact ⟨m,src m,hl,hu,(hard m hm).1,(hard m hm).2⟩

/-- A true sentence, together with soundness and separate nonproof, yields
two-sided nonproof. No proof limit inferred from standard truth alone. -/
theorem two_sided (Proves Pos Neg : Prop)
    (soundNeg : Neg → ¬ Pos)
    (truePos : Pos) (nonproof : ¬ Proves)
    (NegProof : Prop) (sound : NegProof → Neg) :
    ¬ Proves ∧ ¬ NegProof :=
  ⟨nonproof, fun h => soundNeg (sound h) truePos⟩

#print axioms complement_agreement
#print axioms window_truth
#print axioms two_sided
end DesignCapacity2735
