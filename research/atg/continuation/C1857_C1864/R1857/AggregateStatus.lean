import Std
namespace R1857

theorem maximumCovers {ι α : Type} (positive : ι → Prop)
    (inPack : α → ι → Prop) (good : α → Prop) (size : α → Nat)
    (extend : ∀ p i, good p → positive i → ¬ inPack p i →
      ∃ p', good p' ∧ size p < size p')
    (p : α) (hp : good p) (maximal : ∀ p', good p' → size p' ≤ size p) :
    ∀ i, positive i → inPack p i := by
  intro i hi
  by_cases h : inPack p i
  · exact h
  · obtain ⟨p',hg,hs⟩ := extend p i hp hi h
    exact False.elim ((Nat.not_lt_of_ge (maximal p' hg)) hs)

theorem adjacentBoundary {α : Type} (good : α → Prop) (size : α → Nat)
    (p : α) (k : Nat) (_hp : good p) (hk : size p = k)
    (restrict : ∀ x j, good x → j ≤ size x → ∃ y, good y ∧ size y = j)
    (nextNone : ∀ y, good y → size y ≠ k+1) :
    ∀ x, good x → size x ≤ size p := by
  intro x hx
  by_cases h : size x ≤ size p
  · exact h
  · have hxk : k+1 ≤ size x := by omega
    obtain ⟨y,hy,eq⟩ := restrict x (k+1) hx hxk
    exact False.elim (nextNone y hy eq)

theorem aggregateNegative {ι α β : Type} (listed : ι → Prop)
    (val : ι → α → Prop) (bigVal : β → Prop)
    (lift : ∀ i w, listed i → val i w → ∃ z, bigVal z)
    (safe : ∀ z, ¬bigVal z) :
    ∀ i w, listed i → ¬val i w := by
  intro i w hi hw
  obtain ⟨z,hz⟩ := lift i w hi hw
  exact safe z hz

theorem aggregateLift {ι α β : Type} (listed : ι → Prop)
    (val : ι → α → Prop) (bigVal : β → Prop)
    (proj : ∀ z, bigVal z → ∃ i w, listed i ∧ val i w)
    (allNeg : ∀ i w, listed i → ¬val i w) : ∀ z, ¬bigVal z := by
  intro z hz
  obtain ⟨i,w,hi,hw⟩ := proj z hz
  exact allNeg i w hi hw

theorem freshBatchImpossible {ι τ : Type} (issued : ι → Prop)
    (valid : ι → τ → Prop) (eligible : ι → Prop) (batch : ι → τ)
    (covered : ∀ i, eligible i → valid i (batch i))
    (prefixSafety : ∀ i s, valid i s → issued i)
    (i : ι) (h : eligible i) (fresh : ¬issued i) : False :=
  fresh (prefixSafety i (batch i) (covered i h))

theorem actualSearchPackImpossible {ι τ : Type} (eligible : ι → Prop)
    (actualVal : ι → τ → Prop) (packed : τ → Prop)
    (row : τ → ι → τ) (allGood : τ → Prop)
    (hPack : ∀ x, packed x → allGood x)
    (hrows : ∀ x, allGood x → ∀ i, eligible i → actualVal i (row x i))
    (noGood : ∀ x, ¬(∀ i, eligible i → actualVal i (row x i)))
    (out : τ) (hout : packed out) : False :=
  noGood out (hrows out (hPack out hout))

#print axioms maximumCovers
#print axioms adjacentBoundary
#print axioms aggregateNegative
#print axioms aggregateLift
#print axioms freshBatchImpossible
#print axioms actualSearchPackImpossible
end R1857
