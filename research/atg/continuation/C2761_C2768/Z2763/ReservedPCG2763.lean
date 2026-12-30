import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.NormNum

namespace Z2763
open Set

variable {W : Type}

def Strong (NP : Set W → Prop) (g : W → W) : Prop :=
  ∀ s, NP s → s.Infinite → ∃ x, g x ∈ s

theorem iterate_twice (NP : Set W → Prop) (g : W → W)
    (pre : ∀ s, NP s → NP (g ⁻¹' s))
    (diff : ∀ s t, NP s → t.Finite → NP (s \ t))
    (strong : Strong NP g) : Strong NP (g ∘ g) := by
  intro s hs hi
  by_contra hn
  have hf : (g ⁻¹' s).Finite := by
    by_contra hf
    obtain ⟨x,hx⟩ := strong (g ⁻¹' s) (pre s hs) hf
    exact hn ⟨x,hx⟩
  let t := g '' (g ⁻¹' s)
  have ht : t.Finite := hf.image g
  obtain ⟨x,hx⟩ := strong (s \ t) (diff s t hs ht) (hi.diff ht)
  apply hx.2
  exact ⟨x,hx.1,rfl⟩

def Remap (canon : W → Prop) [DecidablePred canon] (fallback y : W) : W :=
  if canon y then fallback else y

theorem unchanged_noncanonical {canon : W → Prop} [DecidablePred canon]
    (fallback y : W) (h : ¬canon y) : Remap canon fallback y = y := by
  simp [Remap,h]

theorem remap_noncanonical {canon : W → Prop} [DecidablePred canon]
    (fallback y : W) (hf : ¬canon fallback) :
    ¬canon (Remap canon fallback y) := by
  unfold Remap
  split <;> assumption

/-- Abstract seed split; actual physical tag framing in the note. -/
def Merge {Seed : Type} (canon : W → Prop) [DecidablePred canon] (fallback : W)
    (base : Seed → W) (proof : Seed → W) : (Seed ⊕ Seed) → W
  | .inl x => Remap canon fallback (base x)
  | .inr x => proof x

theorem no_base_preimage {Seed : Type} {canon : W → Prop} [DecidablePred canon]
    (fallback : W) (base proof : Seed → W) {y : W}
    (hn : ¬canon y) (hmiss : y ∉ range (Merge canon fallback base proof)) :
    y ∉ range base := by
  rintro ⟨x,hx⟩
  apply hmiss
  refine ⟨Sum.inl x,?_⟩
  simp [Merge,hx,Remap,hn]

theorem canonical_exact {Seed F : Type} {canon : W → Prop} [DecidablePred canon]
    (fallback : W) (base proof : Seed → W) (encode : F → W)
    (easy : F → Prop)
    (hf : ¬canon fallback) (hc : ∀ f, canon (encode f))
    (check : ∀ f, (∃ x, proof x = encode f) ↔ easy f)
    (f : F) :
    encode f ∈ range (Merge canon fallback base proof) ↔ easy f := by
  constructor
  · rintro ⟨x,hx⟩
    cases x with
    | inl x =>
      have h := remap_noncanonical fallback (base x) hf
      change Remap canon fallback (base x) = encode f at hx
      rw [hx] at h
      exact (h (hc f)).elim
    | inr x => exact (check f).mp ⟨x,hx⟩
  · intro h
    obtain ⟨x,hx⟩ := (check f).mpr h
    exact ⟨Sum.inr x,hx⟩

theorem canonical_missing {Seed F : Type} {canon : W → Prop} [DecidablePred canon]
    (fallback : W) (base proof : Seed → W) (encode : F → W)
    (easy : F → Prop)
    (hf : ¬canon fallback) (hc : ∀ f, canon (encode f))
    (check : ∀ f, (∃ x, proof x = encode f) ↔ easy f)
    (f : F) :
    encode f ∉ range (Merge canon fallback base proof) ↔ ¬easy f :=
  not_congr (canonical_exact fallback base proof encode easy hf hc check f)

/-- Abstract distinction between Pure and Mixed. If H is an immune
    complement of an NP set A, taking B empty gives Pure but fails Mixed. -/
def Pure (NP : Set W → Prop) (A B : Set W) :=
  ∀ L, NP L → L ⊆ (A ∪ B)ᶜ → L.Finite

def Mixed (NP : Set W → Prop) (A B : Set W) :=
  ∀ L, NP L → Disjoint L B → (L \ A).Finite

theorem abstract_mixed_failure (NP : Set W → Prop) (A : Set W)
    (hNP : NP univ) (h : (Aᶜ).Infinite) :
    ¬ Mixed NP A ∅ := by
  intro hm
  have hf := hm univ hNP (by simp)
  exact h (hf.subset (by intro x hx; exact ⟨trivial,hx⟩))

theorem pure_empty_of_strong (NP : Set W → Prop) (g : W → W)
    (h : Strong NP g) : Pure NP (range g) ∅ := by
  intro L hL hsub
  by_contra hn
  obtain ⟨x,hx⟩ := h L hL hn
  have hh := hsub hx
  exact hh (Or.inl ⟨x,rfl⟩)

def Immune {X : Type} (NP : Set X → Prop) (H : Set X) :=
  ∀ L, NP L → L ⊆ H → L.Finite

theorem reserved_equivalence {Seed F : Type}
    {canon : W → Prop} [DecidablePred canon]
    (fallback : W) (base proof : Seed → W) (encode : F → W)
    (easy : F → Prop) (NPW : Set W → Prop) (NPF : Set F → Prop)
    (hf : ¬canon fallback) (hc : ∀ f, canon (encode f))
    (cover : ∀ y, canon y → ∃ f, encode f = y)
    (inj : Function.Injective encode)
    (check : ∀ f, (∃ x, proof x = encode f) ↔ easy f)
    (outsideNP : ∀ L, NPW L → NPW (L \ {y | canon y}))
    (preNP : ∀ L, NPW L → NPF (encode ⁻¹' L))
    (imageNP : ∀ L, NPF L → NPW (encode '' L))
    (baseImmune : Immune NPW (range base)ᶜ) :
    Immune NPW (range (Merge canon fallback base proof))ᶜ ↔
      Immune NPF {f | ¬easy f} := by
  classical
  constructor
  · intro h L hNP hsub
    have himage : (encode '' L).Finite := by
      apply h (encode '' L) (imageNP L hNP)
      rintro y ⟨f,hfL,rfl⟩
      exact (canonical_missing fallback base proof encode easy hf hc check f).mpr (hsub hfL)
    exact himage.of_finite_image inj.injOn
  · intro h L hNP hsub
    have hout : (L \ {y | canon y}).Finite := by
      apply baseImmune _ (outsideNP L hNP)
      intro y hy
      exact no_base_preimage fallback base proof hy.2 (hsub hy.1)
    have hpre : (encode ⁻¹' L).Finite := by
      apply h _ (preNP L hNP)
      intro f hmem
      exact (canonical_missing fallback base proof encode easy hf hc check f).mp (hsub hmem)
    have himage : (encode '' (encode ⁻¹' L)).Finite := hpre.image encode
    apply (hout.union himage).subset
    intro y hy
    by_cases hh : canon y
    · obtain ⟨f,he⟩ := cover y hh
      exact Or.inr ⟨f,by simpa [he] using hy,he⟩
    · exact Or.inl ⟨hy,hh⟩

#print axioms iterate_twice
#print axioms unchanged_noncanonical
#print axioms remap_noncanonical
#print axioms no_base_preimage
#print axioms canonical_exact
#print axioms canonical_missing
#print axioms abstract_mixed_failure
#print axioms pure_empty_of_strong
#print axioms reserved_equivalence
end Z2763
