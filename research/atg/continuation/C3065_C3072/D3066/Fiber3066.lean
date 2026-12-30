import Mathlib.Data.Finset.Card
namespace ATG.Fiber3066

-- Chevalley-Warning supplies even cardinality. This kernel extracts
-- a non-initial member; the degree-to-parity argument is external.
theorem even_fiber_nonzero {X : Type} (S : Finset X) (zero : X)
    (hz : zero ∈ S) (even : 2 ∣ S.card) :
    ∃ δ ∈ S, δ ≠ zero := by
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨zero,hz⟩
  obtain ⟨k,hk⟩ := even
  have h : 1 < S.card := by omega
  exact Finset.exists_mem_ne h zero

theorem nonzero_preserving {X Y : Type} (S : Finset X) (zero : X)
    (obs : X → Y) (h0 : zero ∈ S) (even : 2 ∣ S.card)
    (fiber : ∀ x∈S, obs x=obs zero) :
    ∃ x, x≠zero ∧ obs x=obs zero := by
  obtain ⟨x,hx,hn⟩ := even_fiber_nonzero S zero h0 even
  exact ⟨x,hn,fiber x hx⟩

-- A switch bit only changes an occurrence within its own private tail.
theorem private_change_keeps_run {X Y : Type} (old new : X → Y)
    (tail used : Finset X) (disjoint : Disjoint tail used)
    (same : ∀ x, x ∉ tail → old x=new x) :
    ∀ x ∈ used, old x=new x := by
  intro x hx
  exact same x (fun hh => Finset.disjoint_left.mp disjoint hh hx)

#print axioms even_fiber_nonzero
#print axioms nonzero_preserving
#print axioms private_change_keeps_run
end ATG.Fiber3066
