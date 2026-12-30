import Init
namespace Z1437

-- Pairing of unary field and unchanged old record is represented here by
-- two existential fields. Ordinary PV framing replaces them with one pair.
def DU {E U F W R : Type} (unary : U → Prop)
    (Q : E → U → F → W → R → Prop) : Prop :=
  ∃ e u, unary u ∧ ∀ f w, ∃ z, Q e u f w z

def DB {E U K F W R : Type} (unary : U → Prop) (key : U → K)
    (Q : E → U → F → W → R → Prop) : Prop :=
  ∃ e k, ∀ f w, ∃ u z, unary u ∧ key u = k ∧ Q e u f w z

theorem padded_binary_forward {E U K F W R : Type}
    (unary : U → Prop) (key : U → K) (Q : E → U → F → W → R → Prop) :
    DU unary Q → DB unary key Q := by
  rintro ⟨e,u,hu,hQ⟩
  refine ⟨e,key u,?_⟩
  intro f w
  obtain ⟨z,hz⟩ := hQ f w
  exact ⟨u,z,hu,rfl,hz⟩

theorem padded_binary_reverse {E U K F W R : Type}
    (unary : U → Prop) (key : U → K) (Q : E → U → F → W → R → Prop)
    (f0 : F) (w0 : W)
    (uniq : ∀ u v, unary u → unary v → key u = key v → u = v) :
    DB unary key Q → DU unary Q := by
  rintro ⟨e,k,hQ⟩
  obtain ⟨u,z0,hu,hk,hz0⟩ := hQ f0 w0
  refine ⟨e,u,hu,?_⟩
  intro f w
  obtain ⟨v,z,hv,hvk,hz⟩ := hQ f w
  have huv : v = u := uniq v u hv hu (hvk.trans hk.symm)
  exact ⟨z,huv ▸ hz⟩

theorem arbitrary_degree_canonicalization {E U F W R : Type}
    (unary : U → Prop) (fill : U → U) (Q : E → U → F → W → R → Prop)
    (canonical : ∀ u, unary (fill u))
    (invariant : ∀ e u f w z, Q e u f w z → Q e (fill u) f w z) :
    (∃ e u, ∀ f w, ∃ z, Q e u f w z) → DU unary Q := by
  rintro ⟨e,u,hQ⟩
  refine ⟨e,fill u,canonical u,?_⟩
  intro f w
  obtain ⟨z,hz⟩ := hQ f w
  exact ⟨z,invariant e u f w z hz⟩

#print axioms padded_binary_forward
#print axioms padded_binary_reverse
#print axioms arbitrary_degree_canonicalization
end Z1437
