import SketchEntropy2730
import ZeroNative2722
namespace D2730
open Finset Classical
open D2626 D2722
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section

variable {K A : Type} [Fintype K] [DecidableEq K] [DecidableEq A]

def acceptedRow (t n g : Nat) (sketch : K → A)
    (decode : Fin (2^t.size) → A → Option (Fin (codeCap n g))) (k : K) :
    Finset (K × Fin (2^t.size)) :=
  ({k} : Finset K).product ((univ : Finset (Fin (2^t.size))).filter
      (fun y => (decode y (sketch k)).map (actualMap t n g) = some y))

theorem random_accept_bound (t n g : Nat) (sketch : K → A)
    (decode : Fin (2^t.size) → A → Option (Fin (codeCap n g))) :
    ((univ : Finset (K × Fin (2^t.size))).filter
      (fun p => (decode p.2 (sketch p.1)).map (actualMap t n g) = some p.2)).card
      ≤ Fintype.card K * 2^(codeBits n g) := by
  have he : ((univ : Finset K).biUnion (acceptedRow t n g sketch decode)) =
      ((univ : Finset (K × Fin (2^t.size))).filter
        (fun p => (decode p.2 (sketch p.1)).map (actualMap t n g) = some p.2)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
      have hi' := Finset.mem_product.mp hi
      have eq : p.1 = i := Finset.mem_singleton.mp hi'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [eq]
        exact (Finset.mem_filter.mp hi'.2).2⟩
    · intro hp
      apply Finset.mem_biUnion.mpr
      exact ⟨p.1, Finset.mem_univ _, Finset.mem_product.mpr
        ⟨by simp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2⟩⟩⟩
  rw [←he]
  have hd : ∀ i ∈ (univ : Finset K), ∀ j ∈ (univ : Finset K), i ≠ j →
      Disjoint (acceptedRow t n g sketch decode i) (acceptedRow t n g sketch decode j) := by
    intro i _ j _ h
    rw [Finset.disjoint_left]
    intro p h1 h2
    have h1' := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    have h2' := Finset.mem_singleton.mp (Finset.mem_product.mp h2).1
    exact h (h1'.symm.trans h2')
  rw [Finset.card_biUnion hd]
  calc
    _ ≤ ∑ _i ∈ (univ : Finset K), 2^(codeBits n g) := by
      apply Finset.sum_le_sum
      intro i _
      simpa [acceptedRow] using actual_verified_inverse_bound t n g (fun y => decode y (sketch i))
    _ = _ := by simp

/-- Lower bound on the actual key-dependent accepted pairs.  The
map out can be any source-aware historical sampler; it need not
be uniformly invertible from its table alone. -/
theorem sampler_match_bound (t n g : Nat)
    (out : K → Fin (codeCap n g)) (sketch : K → A)
    (decode : Fin (2^t.size) → A → Option (Fin (codeCap n g))) (q : Nat) :
    (heavy sketch
      (fun k => (decode (actualMap t n g (out k)) (sketch k)).map
        (actualMap t n g)=some (actualMap t n g (out k))) q).card*q ≤
      ((univ : Finset (K×K)).filter
        (fun p => (decode (actualMap t n g (out p.1)) (sketch p.2)).map
        (actualMap t n g)=some (actualMap t n g (out p.1)))).card :=
by
  convert actual_pair_lower (fun k => actualMap t n g (out k)) sketch decode (actualMap t n g) q using 1
  congr 1
  ext p
  simp

#print axioms random_accept_bound
#print axioms sampler_match_bound
end
end D2730
